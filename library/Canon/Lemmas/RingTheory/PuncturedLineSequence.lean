import Canon.Lemmas.RingTheory.BaseChangeMapGlue
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A line bundle on a punctured sequence of lines

The eventually constant sequences of polynomials are the functions on a sequence of affine lines
with a limit line. The functions `coordinate n`, which are `1` on the first `n` lines and `X` on the
others, are invertible on larger and larger open sets, whose union leaves out only the origin of
the limit line. The sequences divisible by `X` on the lines with odd number form an ideal which is
trivial on each of these open sets, but not compatibly: it is a line bundle on the union that is
trivial on all affine open subsets and not trivial.

## Main definitions

* `LineSequence.coordinateRing`, `LineSequence.coordinate`, `LineSequence.oddIdeal`.

## Main results

* `LineSequence.nonempty_linearEquiv`: the ideal is trivial on each of the open sets.
* `LineSequence.false_of_linearEquivs`: there are no compatible trivializations.
-/

noncomputable section

universe u

open Polynomial Filter

/-- Trivializations of a module where the elements `x n` are invertible that agree where `x 0` is
invertible come from elements that generate the module up to powers of `x n` and are proportional
up to powers of `x 0`. -/
private theorem exists_pow_smul_eq {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M]
    {x : ℕ → k} {R : ℕ → Type u} [∀ n, CommRing (R n)] {φ : ∀ n, k →+* R n}
    (hφ : ∀ n, letI := (φ n).toAlgebra; IsLocalization.Away (x n) (R n))
    {ψ : ∀ n, R n →+* R 0} (hψ : ∀ n, (ψ n).comp (φ n) = φ 0) {N : ℕ → Type u}
    [∀ n, AddCommGroup (N n)] [∀ n, Module (R n) (N n)] {u : ∀ n, M →+ N n}
    (hu : ∀ n, (φ n).IsBaseChangeMap (u n)) {v : ∀ n, N n →+ N 0}
    (hv : ∀ n, (v n).comp (u n) = u 0) (θ : ∀ n, N n ≃ₗ[R n] R n)
    (hθ : ∀ n y, θ 0 (v n y) = ψ n (θ n y)) :
    ∃ (A : ℕ) (p : M), ∀ n, ∃ (B C : ℕ) (q : M),
      x 0 ^ C • x 0 ^ A • q = x 0 ^ C • x n ^ B • p ∧
        ∀ e : M, ∃ (D : ℕ) (a : k), x n ^ D • e = a • q := by
  have H (n) := (RingHom.isBaseChangeMap_iff_of_away (x n) (hφ n) (hu n).map_smul).1 (hu n)
  obtain ⟨A, p, hp⟩ := (H 0).1 ((θ 0).symm 1)
  have hp' : θ 0 (u 0 p) = φ 0 (x 0) ^ A := by
    rw [hp, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  refine ⟨A, p, fun n ↦ ?_⟩
  obtain ⟨B, q, hq⟩ := (H n).1 ((θ n).symm 1)
  have hq' : θ n (u n q) = φ n (x n) ^ B := by
    rw [hq, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hq'' : θ 0 (u 0 q) = φ 0 (x n) ^ B := by
    rw [← hv n, AddMonoidHom.comp_apply, hθ, hq', map_pow, ← RingHom.comp_apply, hψ]
  obtain ⟨C, hC⟩ := (H 0).2 (x 0 ^ A • q - x n ^ B • p) ((θ 0).injective (by
    rw [map_sub, (hu 0).map_smul, (hu 0).map_smul, map_sub, map_smul, map_smul, hp', hq'', map_pow,
      map_pow, smul_eq_mul, smul_eq_mul, mul_comm, sub_self, map_zero]))
  refine ⟨B, C, q, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hC), fun e ↦ ?_⟩
  let := (φ n).toAlgebra
  have := hφ n
  obtain ⟨D, a, ha⟩ := IsLocalization.Away.surj (x n) (θ n (u n e))
  obtain ⟨E, hE⟩ := (H n).2 (x n ^ (B + D) • e - a • q) ((θ n).injective (by
    rw [map_sub, (hu n).map_smul, (hu n).map_smul, map_sub, (θ n).map_smul, (θ n).map_smul, hq',
      map_pow, smul_eq_mul, smul_eq_mul, map_zero, sub_eq_zero, pow_add, mul_assoc,
      mul_comm (_ ^ D)]
    exact (congrArg _ ha).trans (mul_comm _ _)))
  refine ⟨E + (B + D), x n ^ E * a, ?_⟩
  rw [pow_add, mul_smul, mul_smul]
  exact sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hE)

namespace LineSequence

variable (K : Type u) [Field K]

/-- The eventually constant sequences of polynomials. -/
def coordinateRing : Subalgebra K (ℕ → K[X]) where
  carrier := {p | ∃ q, ∀ᶠ j in atTop, p j = q}
  mul_mem' := by
    rintro p p' ⟨q, hq⟩ ⟨q', hq'⟩
    exact ⟨q * q', hq.mp (hq'.mono fun j h' h ↦ by rw [Pi.mul_apply, h, h'])⟩
  add_mem' := by
    rintro p p' ⟨q, hq⟩ ⟨q', hq'⟩
    exact ⟨q + q', hq.mp (hq'.mono fun j h' h ↦ by rw [Pi.add_apply, h, h'])⟩
  algebraMap_mem' r := ⟨algebraMap K K[X] r, .of_forall fun _ ↦ rfl⟩

/-- The function that is `1` on the first `n` lines and `X` on the others. -/
def coordinate (n : ℕ) : coordinateRing K :=
  ⟨fun j ↦ if j < n then 1 else X, X, (eventually_ge_atTop n).mono fun _ h ↦ if_neg h.not_gt⟩

/-- The functions on more lines are multiples of those on fewer lines. -/
theorem coordinate_dvd_coordinate {m n : ℕ} (h : m ≤ n) : coordinate K n ∣ coordinate K m := by
  refine ⟨⟨fun j ↦ if m ≤ j ∧ j < n then X else 1, 1, (eventually_ge_atTop n).mono fun _ h ↦
    if_neg fun h' ↦ h.not_gt h'.2⟩, Subtype.ext (funext fun j ↦ ?_)⟩
  change (if j < m then (1 : K[X]) else X) =
    (if j < n then 1 else X) * if m ≤ j ∧ j < n then X else 1
  split_ifs <;> first | omega | simp

/-- The sequences divisible by `X` on the lines with odd number. -/
def oddIdeal : Ideal (coordinateRing K) where
  carrier := {p | ∀ j, Odd j → X ∣ p.1 j}
  add_mem' hp hq j hj := dvd_add (hp j hj) (hq j hj)
  zero_mem' _ _ := dvd_zero _
  smul_mem' _ _ hp j hj := (hp j hj).mul_left _

variable {K} in
/-- The ideal is trivial where one of the coordinates is invertible. -/
theorem nonempty_linearEquiv {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    {φ : coordinateRing K →+* S} {u : oddIdeal K →+ N} (hu : φ.IsBaseChangeMap u) {n : ℕ}
    (hn : IsUnit (φ (coordinate K n))) : Nonempty (N ≃ₗ[S] S) := by
  let g : coordinateRing K := ⟨fun j ↦ if j < n ∧ Odd j then X else 1, 1,
    (eventually_ge_atTop n).mono fun _ h ↦ if_neg fun h' ↦ h.not_gt h'.1⟩
  have hg0 (j) : g.1 j ≠ 0 := by
    change (if j < n ∧ Odd j then (X : K[X]) else 1) ≠ 0
    split_ifs
    exacts [X_ne_zero, one_ne_zero]
  have hg : Function.Injective (LinearMap.mulLeft (coordinateRing K) g) := fun p q h ↦
    Subtype.ext (funext fun j ↦ mul_left_cancel₀ (hg0 j) (congrFun (congrArg Subtype.val h) j))
  have hI : oddIdeal K ≤ LinearMap.range (LinearMap.mulLeft (coordinateRing K) g) := fun p hp ↦ by
    obtain ⟨q, hq⟩ := p.2
    refine ⟨⟨fun j ↦ if j < n ∧ Odd j then divX (p.1 j) else p.1 j, q, ?_⟩,
      Subtype.ext (funext fun j ↦ ?_)⟩
    · filter_upwards [hq, eventually_ge_atTop n] with j hj hn
      rw [if_neg fun h ↦ hn.not_gt h.1, hj]
    · change (if j < n ∧ Odd j then (X : K[X]) else 1) *
        (if j < n ∧ Odd j then divX (p.1 j) else p.1 j) = p.1 j
      split_ifs with h
      · have := divX_mul_X_add (p.1 j)
        rwa [X_dvd_iff.1 (hp j h.2), C_0, add_zero, mul_comm] at this
      · exact one_mul _
  let l : oddIdeal K →ₗ[coordinateRing K] coordinateRing K :=
    (LinearEquiv.ofInjective _ hg).symm.toLinearMap ∘ₗ Submodule.inclusion hI
  have hl (p) : g * l p = p :=
    congrArg Subtype.val
      ((LinearEquiv.ofInjective _ hg).apply_symm_apply (Submodule.inclusion hI p))
  let e : oddIdeal K := ⟨g * coordinate K n, fun j hj ↦ by
    change X ∣ (if j < n ∧ Odd j then (X : K[X]) else 1) * if j < n then 1 else X
    by_cases h : j < n <;> simp [h, hj]⟩
  have he : l e = coordinate K n := hg (hl e)
  refine hu.nonempty_linearEquiv_of_isUnit l e (fun p ↦ Subtype.ext ?_) (he ▸ hn)
  rw [he]
  change l p * (g * coordinate K n) = coordinate K n * p
  rw [← mul_assoc, mul_comm (l p), hl, mul_comm]

variable {K} in
/-- The ideal has no trivializations on the open sets that agree where the coordinate `0` is
invertible. -/
theorem false_of_linearEquivs {R : ℕ → Type u} [∀ n, CommRing (R n)]
    {φ : ∀ n, coordinateRing K →+* R n}
    (hφ : ∀ n, letI := (φ n).toAlgebra; IsLocalization.Away (coordinate K n) (R n))
    {ψ : ∀ n, R n →+* R 0} (hψ : ∀ n, (ψ n).comp (φ n) = φ 0) {N : ℕ → Type u}
    [∀ n, AddCommGroup (N n)] [∀ n, Module (R n) (N n)] {u : ∀ n, oddIdeal K →+ N n}
    (hu : ∀ n, (φ n).IsBaseChangeMap (u n)) {v : ∀ n, N n →+ N 0}
    (hv : ∀ n, (v n).comp (u n) = u 0) (θ : ∀ n, N n ≃ₗ[R n] R n)
    (hθ : ∀ n y, θ 0 (v n y) = ψ n (θ n y)) : False := by
  obtain ⟨A, p, hp⟩ := exists_pow_smul_eq hφ hψ hu hv θ hθ
  obtain ⟨q₀, hq₀⟩ := p.1.2
  obtain ⟨i, hi⟩ := eventually_atTop.1 hq₀
  let j := 2 * i
  have hj : p.1.1 j = p.1.1 (j + 1) := (hi j (by omega)).trans (hi (j + 1) (by omega)).symm
  obtain ⟨B, C, q, hq, hgen⟩ := hp (j + 2)
  have hpq (i) (hi : i < j + 2) : X ^ A * q.1.1 i = p.1.1 i := by
    have h : X ^ C * (X ^ A * q.1.1 i) = X ^ C * ((if i < j + 2 then 1 else X) ^ B * p.1.1 i) :=
      congrFun (congrArg (fun z : oddIdeal K ↦ z.1.1) hq) i
    rw [if_pos hi, one_pow, one_mul] at h
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h
  let e : oddIdeal K := ⟨⟨fun i ↦ if i = j then 1 else X, X, (eventually_gt_atTop j).mono
    fun _ h ↦ if_neg h.ne'⟩, fun i hi ↦ by
      change X ∣ if i = j then 1 else X
      rw [if_neg fun h : i = j ↦ Nat.not_odd_iff_even.2 (even_two_mul _) (h ▸ hi)]⟩
  obtain ⟨D, a, ha⟩ := hgen e
  have h1 : (if j < j + 2 then 1 else X) ^ D * (if j = j then 1 else X) = a.1 j * q.1.1 j :=
    congrFun (congrArg (fun z : oddIdeal K ↦ z.1.1) ha) j
  rw [if_pos (by omega), if_pos rfl, one_pow, one_mul] at h1
  have h2 : q.1.1 (j + 1) = q.1.1 j := mul_left_cancel₀ (pow_ne_zero A (X_ne_zero (R := K)))
    ((hpq (j + 1) (by omega)).trans (hj.symm.trans (hpq j (by omega)).symm))
  exact not_isUnit_X (isUnit_of_dvd_one ((h2 ▸ q.2 (j + 1) (odd_two_mul_add_one i)).trans
    (Dvd.intro_left _ h1.symm)))

end LineSequence
