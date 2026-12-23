import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Subfactor.TraceExpectation

/-!
# Conditional expectations and dual bases in a Jones tower

In a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` with trace `tr` every level has a conditional expectation onto
the level below that preserves `tr`; it is implemented by the Jones projection. The unit of
`T 2` is a finite sum `∑ j, a j * e 1 * b j` with `a j`, `b j` in `T 1`: such a pair of families
is a pair of dual bases of `T 1` over `T 0`.

## Main definitions

* `Subfactor.Tower.cexp T tr k`: the conditional expectation of `T (k + 1)` onto `T k` that
  preserves `tr`, as a function on the ambient algebra.
* `Subfactor.Tower.IsBasisPair T e a b`: `a`, `b` are families in `T 1` with
  `∑ j, a j * e 1 * b j = 1`.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)

open Classical in
/-- The conditional expectation of `T (k + 1)` onto `T k` that preserves `tr`, as a function on
the ambient algebra: at `x` it is an element `y` of `T k` with `tr (y * z) = tr (x * z)` for all
`z` in `T k`, and `0` if there is none. -/
noncomputable def cexp (k : ℕ) (x : B) : B :=
  if hx : ∃ y ∈ T k, ∀ z ∈ T k, tr (y * z) = tr (x * z) then hx.choose else 0

/-- The families `a`, `b` in `T 1` are dual bases of `T 1` over `T 0`:
`∑ j, a j * e 1 * b j = 1`. -/
def IsBasisPair {n : ℕ} (a b : Fin n → B) : Prop :=
  (∀ j, a j ∈ T 1) ∧ (∀ j, b j ∈ T 1) ∧ ∑ j, a j * e 1 * b j = 1

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The conditional expectations -/

/-- The value of the conditional expectation onto `T k` lies in `T k`. -/
theorem cexp_mem (T : ℕ → StarSubalgebra ℂ B) (tr : B →ₗ[ℂ] ℂ) (k : ℕ) (x : B) :
    cexp T tr k x ∈ T k := by
  unfold cexp
  split_ifs with hx
  · exact hx.choose_spec.1
  · exact zero_mem _

/-- The defining property of the conditional expectation: it has the traces of `x` against
`T k`. -/
theorem tr_cexp_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x z : B} (hx : x ∈ T (k + 1))
    (hz : z ∈ T k) : tr (cexp T tr k x * z) = tr (x * z) := by
  obtain ⟨y, hy, hyz, -⟩ := h.e_mul_mul_e k x hx
  have hex : ∃ y ∈ T k, ∀ z ∈ T k, tr (y * z) = tr (x * z) := ⟨y, hy, hyz⟩
  unfold cexp
  rw [dif_pos hex]
  exact hex.choose_spec.2 z hz

/-- The defining property of the conditional expectation, with the factors exchanged. -/
theorem tr_mul_cexp (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x z : B} (hx : x ∈ T (k + 1))
    (hz : z ∈ T k) : tr (z * cexp T tr k x) = tr (z * x) := by
  rw [h.tr_mul_comm k z hz _ (cexp_mem T tr k x), tr_cexp_mul h hx hz,
    h.tr_mul_comm (k + 1) x hx z (h.mono k hz)]

/-- The conditional expectation preserves the trace. -/
theorem tr_cexp (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T (k + 1)) :
    tr (cexp T tr k x) = tr x := by
  simpa using tr_cexp_mul h hx (one_mem (T k))

/-- The conditional expectation of `x` is the only element of `T k` with the traces of `x`
against `T k`. -/
theorem cexp_eq (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B} (hx : x ∈ T (k + 1))
    (hy : y ∈ T k) (hyx : ∀ z ∈ T k, tr (y * z) = tr (x * z)) : cexp T tr k x = y :=
  h.eq_of_tr_mul_eq (cexp_mem T tr k x) hy fun z hz => by rw [tr_cexp_mul h hx hz, hyx z hz]

/-- The Jones projection implements the conditional expectation. -/
theorem e_mul_mul_e_eq_cexp (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T (k + 1)) : e (k + 1) * x * e (k + 1) = cexp T tr k x * e (k + 1) :=
  h.e_mul_mul_e_eq k hx (cexp_mem T tr k x) fun _ hz => tr_cexp_mul h hx hz

/-- The conditional expectation is homogeneous. -/
theorem cexp_smul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (c : ℂ) {x : B}
    (hx : x ∈ T (k + 1)) : cexp T tr k (c • x) = c • cexp T tr k x :=
  cexp_eq h ((T (k + 1)).smul_mem hx c) ((T k).smul_mem (cexp_mem T tr k x) c) fun z hz => by
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, tr_cexp_mul h hx hz]

/-- The conditional expectation of a finite sum. -/
theorem cexp_sum (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {ι : Type*} (s : Finset ι)
    (x : ι → B) (hx : ∀ i ∈ s, x i ∈ T (k + 1)) :
    cexp T tr k (∑ i ∈ s, x i) = ∑ i ∈ s, cexp T tr k (x i) :=
  cexp_eq h (sum_mem hx) (sum_mem fun i _ => cexp_mem T tr k (x i)) fun z hz => by
    rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => tr_cexp_mul h (hx i hi) hz

/-- The conditional expectation onto `T k` is a map of left modules over `T k`. -/
theorem cexp_mul_left (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {a x : B} (ha : a ∈ T k)
    (hx : x ∈ T (k + 1)) : cexp T tr k (a * x) = a * cexp T tr k x := by
  refine cexp_eq h (mul_mem (h.mono k ha) hx) (mul_mem ha (cexp_mem T tr k x)) fun z hz => ?_
  rw [mul_assoc, h.tr_mul_comm k a ha _ (mul_mem (cexp_mem T tr k x) hz), mul_assoc,
    tr_cexp_mul h hx (mul_mem hz ha), ← mul_assoc,
    h.tr_mul_comm (k + 1) _ (mul_mem hx (h.mono k hz)) a (h.mono k ha), ← mul_assoc]

/-- The conditional expectation onto `T k` is a map of right modules over `T k`. -/
theorem cexp_mul_right (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {a x : B} (ha : a ∈ T k)
    (hx : x ∈ T (k + 1)) : cexp T tr k (x * a) = cexp T tr k x * a := by
  refine cexp_eq h (mul_mem hx (h.mono k ha)) (mul_mem (cexp_mem T tr k x) ha) fun z hz => ?_
  rw [mul_assoc, mul_assoc, tr_cexp_mul h hx (mul_mem ha hz)]

/-- The conditional expectation of `T (k + 2)` onto `T (k + 1)` sends `e (k + 1)` to `τ`. -/
theorem cexp_e (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    cexp T tr (k + 1) (e (k + 1)) = tr (e 1) • (1 : B) :=
  cexp_eq h (h.e_mem k) ((T (k + 1)).smul_mem (one_mem _) _) fun _ hz => (h.tr_e_mul k hz).symm

/-- The conditional expectation of `T (k + 2)` onto `T (k + 1)` on the products
`x * e (k + 1) * y` that span `T (k + 2)`. -/
theorem cexp_mul_e_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B} (hx : x ∈ T (k + 1))
    (hy : y ∈ T (k + 1)) : cexp T tr (k + 1) (x * e (k + 1) * y) = tr (e 1) • (x * y) := by
  rw [mul_assoc, cexp_mul_left h hx (mul_mem (h.e_mem k) (h.mono (k + 1) hy)),
    cexp_mul_right h hy (h.e_mem k), cexp_e h k, smul_mul_assoc, one_mul, mul_smul_comm]

/-- The conditional expectation maps `(T j)' ∩ T (k + 1)` into `(T j)' ∩ T k`, for `j ≤ k`. -/
theorem cexp_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {j k : ℕ} (hjk : j ≤ k)
    {x : B} (hx : x ∈ relativeCommutant (T j) (T (k + 1))) :
    cexp T tr k x ∈ relativeCommutant (T j) (T k) := by
  have hx1 : x ∈ T (k + 1) := (StarSubalgebra.mem_inf.mp hx).2
  have hxc : ∀ a ∈ T j, a * x = x * a := fun a ha =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp (StarSubalgebra.mem_inf.mp hx).1 a ha).1
  refine StarSubalgebra.mem_inf.mpr ⟨(StarSubalgebra.mem_centralizer_iff ℂ).mpr fun a ha => ?_,
    cexp_mem T tr k x⟩
  have key : ∀ a ∈ T j, a * cexp T tr k x = cexp T tr k x * a := fun a ha => by
    rw [← cexp_mul_left h (h.mono_le hjk ha) hx1, hxc a ha,
      cexp_mul_right h (h.mono_le hjk ha) hx1]
  exact ⟨key a ha, key (star a) (star_mem ha)⟩

/-- The function `cexp T tr k` restricts to the conditional expectation of `T (k + 1)` onto
`T k` that preserves the trace. -/
theorem isTraceExpectation_cexp (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    IsTraceExpectation tr (T k) (T (k + 1)) (cexp T tr k) :=
  ⟨h.mono k, fun x hx => ⟨cexp_mem T tr k x, fun _ hz => tr_mul_cexp h hx hz⟩,
    h.tr_mul_comm (k + 1), h.tr_star_mul_self_pos (k + 1)⟩

/-! ### Dual bases -/

/-- Dual bases of `T 1` over `T 0` exist. -/
theorem exists_isBasisPair (h : IsAlgebraicJonesTower T e tr) :
    ∃ (n : ℕ) (a b : Fin n → B), IsBasisPair T e a b := by
  have h1 : (1 : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ T 1, ∃ y ∈ T 1, z = x * e 1 * y} := by
    rw [h.span_eq 0]
    exact one_mem (T 2)
  obtain ⟨n, a, b, ha, hb, hab⟩ := BasicConstruction.exists_sum_eq_of_mem_span h1
  exact ⟨n, a, b, ha, hb, hab.symm⟩

/-- Dual bases expand every element of `T 1` on the left family. -/
theorem IsBasisPair.sum_mul_cexp (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {c : B} (hc : c ∈ T 1) :
    ∑ j, a j * cexp T tr 0 (b j * c) = c :=
  BasicConstruction.sum_mul_eq_of_sum_eq_one (h.tr_star_mul_self_pos 1) (h.mono 0)
    (h.e_mul_mul_e 0) (h.markov 0) h.tau_ne_zero hab.1 hab.2.1 hab.2.2 hc
    (fun i => cexp_mem T tr 0 (b i * c)) fun i _ hz => tr_cexp_mul h (mul_mem (hab.2.1 i) hc) hz

/-- Dual bases expand every element of `T 1` on the right family. -/
theorem IsBasisPair.sum_cexp_mul (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {c : B} (hc : c ∈ T 1) :
    ∑ j, cexp T tr 0 (c * a j) * b j = c :=
  BasicConstruction.sum_mul_eq_of_sum_eq_one' (h.tr_star_mul_self_pos 1) (h.mono 0)
    (h.e_isStarProjection 0) (h.e_mul_mul_e 0) (h.markov 0) h.tau_ne_zero hab.1 hab.2.1 hab.2.2
    hc (fun i => cexp_mem T tr 0 (c * a i)) fun i _ hz => tr_cexp_mul h (mul_mem hc (hab.1 i)) hz

/-- `τ • ∑ j, a j * b j = 1`. -/
theorem IsBasisPair.smul_sum_mul (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) : tr (e 1) • ∑ j, a j * b j = 1 :=
  BasicConstruction.tau_smul_sum_mul_eq_one (h.tr_star_mul_self_pos 1) (h.mono 1) (h.e_mem 0)
    (h.tr_mul_comm 2) (h.markov 0) hab.1 hab.2.1 hab.2.2

/-- For `z` commuting with `T 0`, moving the dual bases `a'`, `b'` through the sum
`∑ j, a j * z * b j`: the common form of the two Casimir lemmas. -/
private theorem IsBasisPair.sum_mul_mul_aux (h : IsAlgebraicJonesTower T e tr) {n n' : ℕ}
    {a b : Fin n → B} {a' b' : Fin n' → B} (hab : IsBasisPair T e a b)
    (hab' : IsBasisPair T e a' b') {z : B} (hz : ∀ x ∈ T 0, z * x = x * z) {m : B}
    (hm : m ∈ T 1) : m * ∑ j, a j * z * b j = ∑ i, a' i * z * (b' i * m) := by
  have h1 : ∀ j, m * a j = ∑ i, a' i * cexp T tr 0 (b' i * (m * a j)) := fun j =>
    (hab'.sum_mul_cexp h (mul_mem hm (hab.1 j))).symm
  have h2 : ∀ i, ∑ j, cexp T tr 0 (b' i * m * a j) * b j = b' i * m := fun i =>
    hab.sum_cexp_mul h (mul_mem (hab'.2.1 i) hm)
  calc m * ∑ j, a j * z * b j
      = ∑ j, ∑ i, a' i * cexp T tr 0 (b' i * (m * a j)) * z * b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h3 : m * (a j * z * b j) = m * a j * z * b j := by simp only [mul_assoc]
        rw [h3]
        conv_lhs => rw [h1 j]
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i, ∑ j, a' i * z * (cexp T tr 0 (b' i * m * a j) * b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (a' i) (cexp T tr 0 _) z, ← hz _ (cexp_mem T tr 0 _), ← mul_assoc,
          mul_assoc (b' i) m (a j), mul_assoc (a' i * z)]
    _ = ∑ i, a' i * z * (b' i * m) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, h2 i]

/-- For `z` commuting with `T 0` the element `∑ j, a j * z * b j` commutes with `T 1`. -/
theorem IsBasisPair.sum_mul_mul_comm (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) {z : B} (hz : ∀ x ∈ T 0, z * x = x * z)
    {m : B} (hm : m ∈ T 1) : (∑ j, a j * z * b j) * m = m * ∑ j, a j * z * b j := by
  rw [hab.sum_mul_mul_aux h hab hz hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- An element that commutes with `T 1` and is killed by `e 1` is zero. -/
theorem eq_zero_of_mul_e_one (h : IsAlgebraicJonesTower T e tr) {d : B}
    (hd : ∀ x ∈ T 1, d * x = x * d) (h0 : d * e 1 = 0) : d = 0 := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair h
  have h1 : d = d * ∑ j, a j * e 1 * b j := by rw [hab.2.2, mul_one]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, hd _ (hab.1 j), mul_assoc (a j), h0, mul_zero, zero_mul]

/-- An element `z` that commutes with `T 0` and satisfies `e 1 * z = z = z * e 1` is recovered
from `∑ j, a j * z * b j` by multiplication with `e 1`. -/
theorem IsBasisPair.sum_mul_mul_mul_e (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) {z : B} (hz : ∀ x ∈ T 0, z * x = x * z)
    (hz1 : e 1 * z = z) (hz2 : z * e 1 = z) :
    (∑ j, a j * z * b j) * e 1 = z ∧ e 1 * ∑ j, a j * z * b j = z := by
  have ha1 := hab.sum_mul_cexp h (one_mem (T 1))
  have hb1 := hab.sum_cexp_mul h (one_mem (T 1))
  simp only [mul_one, one_mul] at ha1 hb1
  constructor
  · have h1 : ∀ j, a j * z * b j * e 1 = a j * cexp T tr 0 (b j) * z := fun j => by
      have h2 : z * b j * e 1 = cexp T tr 0 (b j) * z := by
        calc z * b j * e 1 = z * (e 1 * b j * e 1) := by
              rw [← mul_assoc z, ← mul_assoc z, hz2]
          _ = cexp T tr 0 (b j) * (z * e 1) := by
              rw [e_mul_mul_e_eq_cexp h (hab.2.1 j), ← mul_assoc, hz _ (cexp_mem T tr 0 _),
                mul_assoc]
          _ = cexp T tr 0 (b j) * z := by rw [hz2]
      rw [mul_assoc (a j), mul_assoc (a j), h2, ← mul_assoc]
    rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, ha1, one_mul]
  · have h1 : ∀ j, e 1 * (a j * z * b j) = z * (cexp T tr 0 (a j) * b j) := fun j => by
      have h2 : e 1 * a j * z = z * cexp T tr 0 (a j) := by
        calc e 1 * a j * z = e 1 * a j * e 1 * z := by rw [mul_assoc (e 1 * a j), hz1]
          _ = cexp T tr 0 (a j) * z := by
              rw [e_mul_mul_e_eq_cexp h (hab.1 j), mul_assoc, hz1]
          _ = z * cexp T tr 0 (a j) := (hz _ (cexp_mem T tr 0 _)).symm
      rw [← mul_assoc, ← mul_assoc, h2, mul_assoc]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, hb1, mul_one]

end Tower

end Subfactor
