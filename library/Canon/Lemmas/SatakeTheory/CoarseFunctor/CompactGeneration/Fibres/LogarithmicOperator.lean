import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.PolynomialExtension
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# A coordinate and its logarithm

Let `u` be a unit and `D` a linear operator on a module `V` with `D u = u D + 1`, and let `Y` be a
subspace that `D` and `u` preserve, on which `D` is locally nilpotent, and such that every element
of `V` lies in `Y` after multiplication by a power of `u`.  So `Y = K[u]` and `V = K[u, 1 / u]` for
the kernel `K` of `D`.  Adjoin a variable `l` with `D l = 1 / u` to `V`.  Then `D` is bijective on
`V[l]` modulo `Y`.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.logDeriv_surjective`: `D` is onto on `V[l]`.
* `SatakeTheory.CoarseFunctor.Fibres.exists_monomial_eq_of_logDeriv_eq`: what `D` takes to `Y` lies in
  `Y`.
-/

noncomputable section

namespace SatakeTheory.CoarseFunctor.Fibres

variable {k B V : Type*} [Field k] [CommRing B] [AddCommGroup V] [Module k V] [Module B V] {u : Bˣ}
  {D : Module.End k V}

section Coordinate

variable (hD : ∀ v, D (u • v) = u • D v + v)

include hD

/-- The derivative of a product with a power of the coordinate. -/
theorem apply_zpow_smul (z : ℤ) (v : V) : D (u ^ z • v) = u ^ z • D v + z • u ^ (z - 1) • v := by
  have h (z : ℤ) (v : V) : u • u ^ (z - 1) • v = u ^ z • v := by
    rw [smul_smul, ← zpow_one_add, add_sub_cancel]
  induction z generalizing v with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, mul_comm, mul_smul, hD, ih, smul_add, smul_comm u (i : ℤ), h, add_smul,
      one_smul, mul_smul, add_sub_cancel_right, add_assoc]
  | pred i ih =>
    refine MulAction.injective u ?_
    have e := hD (u ^ (-(i : ℤ) - 1) • v)
    rw [h, ih] at e
    beta_reduce
    rw [eq_sub_of_add_eq e.symm, smul_add, h, smul_comm u, h, sub_smul, one_smul, add_sub_assoc]

/-- Powers of `D` and the Euler operator. -/
theorem pow_apply_smul_apply (n : ℕ) (v : V) :
    (D ^ n) (u • D v) = u • (D ^ (n + 1)) v + n • (D ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, hD, map_nsmul, ← Module.End.mul_apply,
      ← pow_succ', ← Module.End.mul_apply, ← pow_succ', add_smul, one_smul, add_assoc,
      add_comm (n • _)]

/-- The top derivative of a power of the coordinate. -/
theorem pow_apply_pow_smul (n : ℕ) {v : V} (hv : D v = 0) :
    (D ^ n) (u ^ (n : ℤ) • v) = (n.factorial : k) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, apply_zpow_smul hD, hv, smul_zero, zero_add, map_zsmul,
      Nat.cast_succ, add_sub_cancel_right, ih, ← Int.cast_smul_eq_zsmul k, smul_smul,
      Nat.factorial_succ]
    push_cast
    rfl

variable [CharZero k]

/-- An eigenvector of the Euler operator that a power of `D` kills is zero unless its eigenvalue is
a small natural number. -/
theorem eq_zero_of_smul_apply_eq {z : ℤ} {n : ℕ} (hz : ∀ i < n, (i : ℤ) ≠ z) {v : V}
    (hv : u • D v = z • v) (hn : (D ^ n) v = 0) : v = 0 := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    refine ih (fun i hi => hz i (by omega)) ?_
    have h := pow_apply_smul_apply hD n v
    rw [hn, hv, smul_zero, zero_add, map_zsmul, ← natCast_zsmul, ← sub_eq_zero, ← sub_smul,
      ← Int.cast_smul_eq_zsmul k] at h
    refine (smul_eq_zero.1 h).resolve_left ?_
    exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hz n (by omega)).symm)

/-- Primitives of multiples of constants by powers of the coordinate. -/
theorem apply_inv_smul_zpow {z : ℤ} (hz : z + 1 ≠ 0) {x : V} (hx : D x = 0) :
    D (((z : k) + 1)⁻¹ • u ^ (z + 1) • x) = u ^ z • x := by
  rw [map_smul, apply_zpow_smul hD, hx, smul_zero, zero_add, add_sub_cancel_right,
    ← Int.cast_smul_eq_zsmul k, Int.cast_add, Int.cast_one, inv_smul_smul₀]
  exact_mod_cast hz

end Coordinate

section Subspace

variable {Y : Submodule k V}

theorem pow_apply_mem (hYD : ∀ y ∈ Y, D y ∈ Y) (i : ℕ) {x : V} (hx : x ∈ Y) : (D ^ i) x ∈ Y := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hYD _ ih

theorem pow_smul_mem (hYu : ∀ y ∈ Y, u • y ∈ Y) (i : ℕ) {x : V} (hx : x ∈ Y) :
    u ^ (i : ℤ) • x ∈ Y := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [Nat.cast_succ, zpow_add_one, mul_comm, mul_smul]
    exact hYu _ ih

variable [CharZero k] (hD : ∀ v, D (u • v) = u • D v + v) (hYD : ∀ y ∈ Y, D y ∈ Y)
  (hYu : ∀ y ∈ Y, u • y ∈ Y)

include hD hYD hYu

/-- The powers of the coordinate generate over the constants. -/
theorem mem_span_of_pow_apply_eq_zero {n : ℕ} {y : V} (hy : y ∈ Y) (hn : (D ^ n) y = 0) :
    y ∈ Submodule.span k {z | ∃ (i : ℕ) (x : V), x ∈ Y ∧ D x = 0 ∧ z = u ^ (i : ℤ) • x} := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    rw [hn]
    exact zero_mem _
  | succ n ih =>
    have hx : D ((D ^ n) y) = 0 := by rwa [← Module.End.mul_apply, ← pow_succ']
    rw [← sub_add_cancel y ((n.factorial : k)⁻¹ • u ^ (n : ℤ) • (D ^ n) y)]
    refine add_mem
      (ih (Y.sub_mem hy (Y.smul_mem _ (pow_smul_mem hYu n (pow_apply_mem hYD n hy)))) ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, _, pow_apply_mem hYD n hy, hx, rfl⟩))
    rw [map_sub, map_smul, pow_apply_pow_smul hD n hx, inv_smul_smul₀, sub_self]
    exact Nat.cast_ne_zero.2 n.factorial_ne_zero

variable (hYn : ∀ y ∈ Y, ∃ n, (D ^ n) y = 0)

include hYn

/-- `D` is onto on `Y`. -/
theorem exists_mem_apply_eq {y : V} (hy : y ∈ Y) : ∃ x ∈ Y, D x = y := by
  obtain ⟨n, hn⟩ := hYn y hy
  have h : Submodule.span k {z | ∃ (i : ℕ) (x : V), x ∈ Y ∧ D x = 0 ∧ z = u ^ (i : ℤ) • x} ≤
      Y.map D := by
    rw [Submodule.span_le]
    rintro _ ⟨i, x, hx, hx₀, rfl⟩
    exact ⟨_, Y.smul_mem _ (pow_smul_mem hYu (i + 1) hx),
      apply_inv_smul_zpow hD (Nat.cast_add_one_ne_zero i) hx₀⟩
  exact h (mem_span_of_pow_apply_eq_zero hD hYD hYu hy hn)

variable [SMulCommClass Bˣ k V] (hY : ∀ v, ∃ n : ℕ, u ^ (n : ℤ) • v ∈ Y)

include hY

/-- Up to values of `D`, every element is a constant divided by the coordinate. -/
theorem exists_eq_apply_add (v : V) :
    ∃ w, ∃ x ∈ Y, D x = 0 ∧ v = D w + u ^ (-1 : ℤ) • x := by
  obtain ⟨m, hm⟩ := hY v
  obtain ⟨n, hn⟩ := hYn _ hm
  have h (y : V) (hy : y ∈ Submodule.span k {z | ∃ (i : ℕ) (x : V), x ∈ Y ∧ D x = 0 ∧
      z = u ^ (i : ℤ) • x}) :
      ∃ w, ∃ x ∈ Y, D x = 0 ∧ u ^ (-m : ℤ) • y = D w + u ^ (-1 : ℤ) • x := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, x, hx, hx₀, rfl⟩ := hy
      rw [smul_smul, ← zpow_add]
      by_cases hi : (-m + i : ℤ) + 1 = 0
      · exact ⟨0, x, hx, hx₀, by rw [map_zero, zero_add, eq_neg_of_add_eq_zero_left hi]⟩
      · exact ⟨_, 0, Y.zero_mem, map_zero D, by rw [apply_inv_smul_zpow hD hi hx₀]; simp⟩
    | zero => exact ⟨0, 0, Y.zero_mem, map_zero D, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨w, x, hx, hx₀, h⟩ := h
      obtain ⟨w', x', hx', hx₀', h'⟩ := h'
      refine ⟨w + w', x + x', Y.add_mem hx hx', by rw [map_add, hx₀, hx₀', add_zero], ?_⟩
      rw [smul_add, h, h', map_add, smul_add]
      abel
    | smul a y _ h =>
      obtain ⟨w, x, hx, hx₀, h⟩ := h
      refine ⟨a • w, a • x, Y.smul_mem a hx, by rw [map_smul, hx₀, smul_zero], ?_⟩
      rw [smul_comm, h, smul_add, map_smul, smul_comm _ a]
  obtain ⟨w, x, hx, hx₀, h⟩ := h _ (mem_span_of_pow_apply_eq_zero hD hYD hYu hm hn)
  refine ⟨w, x, hx, hx₀, ?_⟩
  rw [← h, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

omit hYu in
/-- A nonzero constant divided by the coordinate has no primitive, and elements with derivative zero
lie in `Y`. -/
theorem eq_zero_and_mem {v x : V} (hx : D x = 0) (h : D v = u ^ (-1 : ℤ) • x) :
    x = 0 ∧ v ∈ Y := by
  obtain ⟨n, hn⟩ := hY v
  obtain ⟨y, hy⟩ : ∃ y, y = u ^ (n : ℤ) • v := ⟨_, rfl⟩
  rw [← hy] at hn
  have hE : u • D y = (n : ℤ) • y + u ^ (n : ℤ) • x := by
    rw [hy, apply_zpow_smul hD, h, smul_add, smul_smul _ _ x, ← zpow_add, smul_smul _ _ x,
      ← zpow_one_add, smul_comm u (n : ℤ), smul_smul u, ← zpow_one_add, add_comm]
    congr 4 <;> ring
  have hw : u • (D ^ (n + 1)) y = (n.factorial : k) • x := by
    have e := congrArg (D ^ n) hE
    rw [pow_apply_smul_apply hD, map_add, pow_apply_pow_smul hD n hx, map_zsmul, natCast_zsmul,
      add_comm] at e
    exact add_left_cancel e
  have hw₀ : (D ^ (n + 1)) y = 0 := by
    obtain ⟨m, hm⟩ := hYn _ (pow_apply_mem hYD (n + 1) hn)
    refine eq_zero_of_smul_apply_eq hD (z := -1) (fun i _ => by omega) ?_ hm
    have e := hD ((D ^ (n + 1)) y)
    rw [hw, map_smul, hx, smul_zero] at e
    rw [neg_one_smul, eq_neg_of_add_eq_zero_left e.symm]
  have hn₀ : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  obtain rfl : x = 0 := by
    rw [hw₀, smul_zero] at hw
    exact (smul_eq_zero.1 hw.symm).resolve_left hn₀
  refine ⟨rfl, ?_⟩
  have hc : D ((D ^ n) y) = 0 := by rwa [← Module.End.mul_apply, ← pow_succ']
  have e : y - (n.factorial : k)⁻¹ • u ^ (n : ℤ) • (D ^ n) y = 0 := by
    refine eq_zero_of_smul_apply_eq hD (z := n) (n := n) (fun i hi => by omega) ?_ ?_
    · rw [map_sub, smul_sub, hE, smul_zero, add_zero, map_smul, apply_zpow_smul hD, hc, smul_zero,
        zero_add, smul_sub, smul_comm u, smul_comm u, smul_smul u, ← zpow_one_add, add_sub_cancel,
        smul_comm (n.factorial : k)⁻¹ (n : ℤ)]
    · rw [map_sub, map_smul, pow_apply_pow_smul hD n hc, inv_smul_smul₀ hn₀, sub_self]
  have e' : v = (n.factorial : k)⁻¹ • (D ^ n) y := by
    refine MulAction.injective (u ^ (n : ℤ)) ?_
    beta_reduce
    rw [smul_comm, ← hy]
    exact sub_eq_zero.1 e
  rw [e']
  exact Y.smul_mem _ (pow_apply_mem hYD n hn)

end Subspace

section Logarithm

open PolynomialExtension

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [Module A B] [LieRingModule L B]
  {c : Unit → oneCocycles A L B}

variable (u D c) in
/-- The operator `D` on polynomials in a variable `l` with `D l = 1 / u`. -/
def logDeriv : PolynomialExtension c V →+ PolynomialExtension c V :=
  map c D.toAddMonoidHom + (DistribSMul.toAddMonoidHom _ u⁻¹).comp (deriv c V ())

theorem logDeriv_monomial (i : ℕ) (v : V) :
    logDeriv u D c (monomial c (Finsupp.single () i) v) = monomial c (Finsupp.single () i) (D v) +
      i • monomial c (Finsupp.single () (i - 1)) (u⁻¹ • v) := by
  change map c _ _ + u⁻¹ • deriv c V () _ = _
  rw [map_monomial, deriv_monomial, Finsupp.single_eq_same, ← Finsupp.single_tsub, smul_comm,
    Units.smul_def, smul_monomial]
  rfl

theorem coeff_logDeriv (i : ℕ) (z : PolynomialExtension c V) :
    coeff (Finsupp.single () i) (logDeriv u D c z) = D (coeff (Finsupp.single () i) z) +
      (i + 1) • u⁻¹ • coeff (Finsupp.single () (i + 1)) z := by
  change coeff _ (map c _ _ + u⁻¹ • deriv c V () _) = _
  rw [map_add, coeff_map, Units.smul_def, coeff_smul, coeff_deriv, ← Finsupp.single_add,
    Finsupp.single_eq_same, smul_comm]
  rfl

variable [CharZero k] [SMulCommClass Bˣ k V] {Y : Submodule k V}
  (hD : ∀ v, D (u • v) = u • D v + v) (hYD : ∀ y ∈ Y, D y ∈ Y) (hYu : ∀ y ∈ Y, u • y ∈ Y)
  (hYn : ∀ y ∈ Y, ∃ n, (D ^ n) y = 0) (hY : ∀ v, ∃ n : ℕ, u ^ (n : ℤ) • v ∈ Y)

include hD hYD hYu hYn hY

/-- **The operator is onto** once a logarithm of the coordinate is adjoined. -/
theorem logDeriv_surjective : Function.Surjective (logDeriv u D c) := by
  have h (i : ℕ) (v : V) : monomial c (Finsupp.single () i) v ∈ (logDeriv u D c).range := by
    induction i generalizing v with
    | zero =>
      obtain ⟨w, x, hx, hx₀, hv⟩ := exists_eq_apply_add hD hYD hYu hYn hY v
      refine ⟨monomial c (Finsupp.single () 0) w + monomial c (Finsupp.single () 1) x, ?_⟩
      rw [map_add, logDeriv_monomial, logDeriv_monomial, hx₀, hv, zpow_neg_one]
      simp
    | succ i ih =>
      obtain ⟨w, x, hx, hx₀, hv⟩ := exists_eq_apply_add hD hYD hYu hYn hY v
      obtain ⟨z, hz⟩ := ih (u⁻¹ • w)
      have hi : ((i + 2 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      refine ⟨monomial c (Finsupp.single () (i + 1)) w - (i + 1) • z +
        monomial c (Finsupp.single () (i + 2)) (((i + 2 : ℕ) : k)⁻¹ • x), ?_⟩
      rw [map_add, map_sub, logDeriv_monomial, map_nsmul, hz, logDeriv_monomial, hv, zpow_neg_one,
        LinearMap.map_smul D, hx₀, smul_zero, map_zero, zero_add, Nat.add_sub_cancel,
        add_sub_cancel_right, map_add, ← map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_comm u⁻¹,
        smul_inv_smul₀ hi]
      rfl
  intro z
  induction z using induction_on with
  | hm m v =>
    rw [Finsupp.unique_single m]
    exact h _ v
  | ha p q hp hq => exact (logDeriv u D c).range.add_mem hp hq

/-- **The elements that the operator takes to constants in `Y`** are constants in `Y`. -/
theorem exists_monomial_eq_of_logDeriv_eq {z : PolynomialExtension c V} {y : V} (hy : y ∈ Y)
    (h : logDeriv u D c z = monomial c 0 y) : ∃ x ∈ Y, monomial c 0 x = z := by
  obtain ⟨y', hy', rfl⟩ := exists_mem_apply_eq hD hYD hYu hYn hy
  have hi (i : ℕ) (z : PolynomialExtension c V) (hz : logDeriv u D c z = 0) :
      D (coeff (Finsupp.single () i) z) +
        (i + 1) • u⁻¹ • coeff (Finsupp.single () (i + 1)) z = 0 := by
    rw [← coeff_logDeriv, hz, map_zero]
  have hn (n : ℕ) (z : PolynomialExtension c V) (hz : logDeriv u D c z = 0)
      (h : ∀ i > n, coeff (Finsupp.single () i) z = 0) : ∃ x ∈ Y, monomial c 0 x = z := by
    induction n with
    | zero =>
      refine ⟨coeff 0 z, (eq_zero_and_mem hD hYD hYn hY (map_zero D) ?_).2, ext fun m => ?_⟩
      · have := hi 0 z hz
        rw [h _ (Nat.succ_pos 0), smul_zero, smul_zero, add_zero, Finsupp.single_zero] at this
        exact this.trans (smul_zero _).symm
      · classical
        rw [coeff_monomial]
        split_ifs with hm
        · rw [hm]
        · rw [Finsupp.unique_single m, h _ (Nat.pos_of_ne_zero fun h₀ => hm ?_)]
          rw [Finsupp.unique_single m, h₀, Finsupp.single_zero]
    | succ n ih =>
      refine ih fun i hin => ?_
      obtain rfl | hin := Nat.eq_or_lt_of_le hin
      · have h₁ := hi (n + 1) z hz
        rw [h (n + 1 + 1) (by omega), smul_zero, smul_zero, add_zero] at h₁
        have h₂ := (eq_zero_and_mem hD hYD hYn hY
          (x := -((n + 1) • coeff (Finsupp.single () (n + 1)) z)) (by
            rw [map_neg, map_nsmul, h₁, smul_zero, neg_zero])
          (by rw [smul_neg, zpow_neg_one, smul_comm]
              exact eq_neg_of_add_eq_zero_left (hi n z hz))).1
        rw [neg_eq_zero, ← Nat.cast_smul_eq_nsmul k] at h₂
        exact (smul_eq_zero.1 h₂).resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero)
      · exact h i hin
  have h₀ : logDeriv u D c (z - monomial c 0 y') = 0 := by
    have := logDeriv_monomial (u := u) (D := D) (c := c) 0 y'
    rw [Finsupp.single_zero, zero_smul, add_zero] at this
    rw [map_sub, h, this, sub_self]
  obtain ⟨n, h'⟩ := exists_coeff_single_eq_zero (z - monomial c 0 y')
  obtain ⟨x, hx, hz⟩ := hn n _ h₀ h'
  exact ⟨x + y', Y.add_mem hx hy', by rw [map_add, hz, sub_add_cancel]⟩

end Logarithm

end SatakeTheory.CoarseFunctor.Fibres
