import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Substitution
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Bott–Samelson modules in coordinates

For a word `w` and a weight `l` the module `bottSamelson C w l` consists of the polynomials in the
coordinates of `w` that are regular on the whole Bott–Samelson tower: for `w = i w'`, with first
coordinate `t`, every coefficient in `t` lies in the module of `w'`, and in the second chart
`u = 1 / t` the function `T (1 / t) * exp (-(1 / t) e_i)` of the polynomial has no pole. The
second condition is the vanishing of the linear map `cech`.

## Main definitions

* `Canon.BottSamelson.chart`: the polynomial in the second chart, before the torus factor.
* `Canon.BottSamelson.cech`: its polar part.
* `Canon.BottSamelson.bottSamelson`: the module.
* `Canon.BottSamelson.dropFirst`: the restriction to the word without its first letter.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I]
  {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → I) (l : I → ℤ)

/-- The coefficient of the power `a` of the first coordinate. -/
def coeffFirst (a : ℕ) : MvPolynomial (Fin (n + 1)) R →ₗ[R] MvPolynomial (Fin n) R :=
  ((Polynomial.lcoeff (MvPolynomial (Fin n) R) a).restrictScalars R).comp
    (finSuccEquiv R n).toLinearMap

lemma coeffFirst_apply (a : ℕ) (P : MvPolynomial (Fin (n + 1)) R) :
    coeffFirst a P = (finSuccEquiv R n P).coeff a := rfl

lemma coeff_coeffFirst (a : ℕ) (m : Fin n →₀ ℕ) (P : MvPolynomial (Fin (n + 1)) R) :
    coeff m (coeffFirst a P) = coeff (m.cons a) P :=
  finSuccEquiv_coeff_coeff m P a

lemma coeffFirst_ext {P Q : MvPolynomial (Fin (n + 1)) R}
    (h : ∀ a, coeffFirst a P = coeffFirst a Q) : P = Q :=
  (finSuccEquiv R n).injective (Polynomial.ext h)

/-- Setting the first coordinate to zero. -/
def dropFirst : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Fin.cases 0 X)

lemma dropFirst_eq_coeffFirst (P : MvPolynomial (Fin (n + 1)) R) :
    dropFirst P = coeffFirst 0 P := by
  rw [coeffFirst_apply, Polynomial.coeff_zero_eq_eval_zero]
  induction P using MvPolynomial.induction_on with
  | C r => simp [dropFirst, finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    cases k using Fin.cases with
    | zero => simp [dropFirst, finSuccEquiv_X_zero]
    | succ k => simp [dropFirst, finSuccEquiv_X_succ]

/-- The Laurent series of a power series in `c` at `c = -u`. -/
def atNeg {A : Type*} [CommRing A] : PowerSeries A →+* LaurentSeries A :=
  (HahnSeries.ofPowerSeries ℤ A).comp (PowerSeries.rescale (-1))

/-- The substitution of the second chart: `t ↦ 1 / u`, inner coordinates acted on by
`exp (-u e_i)`. -/
def chartHom (i : I) : MvPolynomial (Fin (n + 1)) R →+* LaurentSeries (MvPolynomial (Fin n) R) :=
  (Polynomial.eval₂RingHom (atNeg.comp (expSubst C w i).toRingHom)
    (HahnSeries.single (-1 : ℤ) 1)).comp (finSuccEquiv R n).toRingHom

/-- A polynomial on the word `i w` in the second chart, before the torus factor. -/
def chart (i : I) (P : MvPolynomial (Fin (n + 1)) R) : LaurentSeries (MvPolynomial (Fin n) R) :=
  atNeg (↑(pivot (R := R) w i n ^ l i) : PowerSeries (MvPolynomial (Fin n) R)) * chartHom C w i P

lemma coeff_atNeg {A : Type*} [CommRing A] (f : PowerSeries A) (d : ℤ) :
    (atNeg f).coeff d = if 0 ≤ d then (-1) ^ d.toNat * PowerSeries.coeff d.toNat f else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [atNeg, PowerSeries.coeff_rescale]
  · rw [atNeg, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, rfl⟩
    simp at h

/-- The coefficient of `u ^ d` in the second chart. -/
lemma coeff_chart {i : I} {P : MvPolynomial (Fin (n + 1)) R} {N : ℕ}
    (hN : (finSuccEquiv R n P).natDegree < N) (d : ℤ) :
    (chart C w l i P).coeff d = ∑ a ∈ range N,
      if 0 ≤ d + a then (-1) ^ (d + a).toNat * dividedE C w l i (d + a).toNat (coeffFirst a P)
      else 0 := by
  simp only [chart, chartHom, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
    AlgHom.toRingHom_eq_coe]
  rw [show (finSuccEquiv R n).toRingEquiv.toRingHom P = finSuccEquiv R n P from rfl]
  rw [Polynomial.eval₂_eq_sum_range' _ hN, mul_sum, HahnSeries.coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, RingHom.comp_apply, ← map_mul, HahnSeries.single_pow, one_pow,
    HahnSeries.coeff_mul_single, mul_one, coeff_atNeg]
  simp [dividedE_apply, expAct_apply, coeffFirst_apply, sub_neg_eq_add]

lemma coeff_chart_smul (i : I) (r : R) (P : MvPolynomial (Fin (n + 1)) R) (d : ℤ) :
    (chart C w l i (r • P)).coeff d = r • (chart C w l i P).coeff d := by
  rw [coeff_chart C w l (N := (finSuccEquiv R n P).natDegree + 1) (lt_of_le_of_lt
      (by rw [map_smul]; exact Polynomial.natDegree_smul_le r _) (Nat.lt_succ_self _)),
    coeff_chart C w l (Nat.lt_succ_self _), smul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The polar part in the second chart: at the monomial `m` and at `e : ℕ` the coefficient of
`u ^ (-1 - e)` after the torus factor. It vanishes exactly on the regular polynomials. -/
def cech (i : I) : MvPolynomial (Fin (n + 1)) R →ₗ[R] (Fin n →₀ ℕ) → ℕ → R where
  toFun P m e := coeff m ((chart C w l i P).coeff (-pairing C w l i m - 1 - e))
  map_add' P Q := by
    ext m e
    simp [chart, mul_add]
  map_smul' r P := by
    ext m e
    simp [coeff_chart_smul]

lemma cech_eq_zero_iff {i : I} {P : MvPolynomial (Fin (n + 1)) R} :
    cech C w l i P = 0 ↔
      ∀ (m : Fin n →₀ ℕ) (d : ℤ), d + pairing C w l i m < 0 →
        coeff m ((chart C w l i P).coeff d) = 0 := by
  constructor
  · intro h m d hd
    have hm := congrFun (congrFun h m) (-pairing C w l i m - 1 - d).toNat
    rw [show d = -pairing C w l i m - 1 - ((-pairing C w l i m - 1 - d).toNat : ℤ) by omega]
    exact hm
  · intro h
    ext m e
    exact h m _ (by omega)

set_option linter.unusedVariables false in
/-- The Bott–Samelson module of the word `w` in the weight `l`. -/
def bottSamelson : {n : ℕ} → (Fin n → I) → Submodule R (MvPolynomial (Fin n) R)
  | 0, _ => ⊤
  | n + 1, w =>
    (⨅ a, (bottSamelson (Fin.tail w)).comap (coeffFirst a)) ⊓
      LinearMap.ker (cech C (Fin.tail w) l (w 0))

@[simp] lemma bottSamelson_zero (w : Fin 0 → I) : bottSamelson (R := R) C l w = ⊤ := by
  simp [bottSamelson]

lemma mem_bottSamelson_succ {w : Fin (n + 1) → I} {P : MvPolynomial (Fin (n + 1)) R} :
    P ∈ bottSamelson C l w ↔
      (∀ a, coeffFirst a P ∈ bottSamelson C l (Fin.tail w)) ∧
        cech C (Fin.tail w) l (w 0) P = 0 := by
  simp [bottSamelson]

lemma mem_bottSamelson_cons {i : I} {P : MvPolynomial (Fin (n + 1)) R} :
    P ∈ bottSamelson C l (Fin.cons i w : Fin (n + 1) → I) ↔
      (∀ a, coeffFirst a P ∈ bottSamelson C l w) ∧ cech C w l i P = 0 := by
  rw [mem_bottSamelson_succ, Fin.tail_cons, Fin.cons_zero]

lemma dropFirst_mem_bottSamelson {w : Fin (n + 1) → I} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : P ∈ bottSamelson C l w) : dropFirst P ∈ bottSamelson C l (Fin.tail w) := by
  rw [dropFirst_eq_coeffFirst]
  exact ((mem_bottSamelson_succ C l).1 hP).1 0

/-- The bound on the exponents of the first coordinate. -/
lemma natDegree_le_pairing {w : Fin (n + 1) → I} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : P ∈ bottSamelson C l w) {m : Fin n →₀ ℕ}
    (hm : coeff m (coeffFirst (finSuccEquiv R n P).natDegree P) ≠ 0) :
    ((finSuccEquiv R n P).natDegree : ℤ) ≤ pairing C (Fin.tail w) l (w 0) m := by
  by_contra hlt
  have h := (cech_eq_zero_iff C _ l).1 ((mem_bottSamelson_succ C l).1 hP).2 m
    (-((finSuccEquiv R n P).natDegree : ℤ)) (by omega)
  rw [coeff_chart C _ l (Nat.lt_succ_self _)] at h
  rw [sum_range_succ, sum_eq_zero fun a ha => if_neg ?_, zero_add, if_pos (by simp)] at h
  · simp at h
    exact hm h
  · have := mem_range.1 ha
    omega

/-- The degrees on a Bott–Samelson module are bounded. -/
lemma exists_totalDegree_le : ∀ {n : ℕ} (w : Fin n → I),
    ∃ N : ℕ, ∀ P ∈ bottSamelson (R := R) C l w, P.totalDegree ≤ N
  | 0, _ => ⟨0, fun P _ => by
      refine Finset.sup_le fun m _ => ?_
      simp [Subsingleton.elim m 0]⟩
  | n + 1, w => by
    obtain ⟨N, hN⟩ := exists_totalDegree_le (Fin.tail w)
    refine ⟨(l (w 0)).natAbs + (∑ k, N * (C.a (w 0) (Fin.tail w k)).natAbs) + N, fun P hP => ?_⟩
    obtain ⟨h1, -⟩ := (mem_bottSamelson_succ C l).1 hP
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, m', rfl⟩ : ∃ a m', Finsupp.cons a m' = m := ⟨_, _, m.cons_tail⟩
    have hm' : m' ∈ (coeffFirst a P).support := by
      rw [mem_support_iff, coeff_coeffFirst]
      exact mem_support_iff.1 hm
    have ha : a ≤ (finSuccEquiv R n P).natDegree :=
      Polynomial.le_natDegree_of_ne_zero fun h => by
        rw [coeffFirst_apply, h] at hm'
        simp at hm'
    obtain ⟨m₀, hm₀⟩ : (coeffFirst (finSuccEquiv R n P).natDegree P).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty]
      refine Polynomial.leadingCoeff_ne_zero.2 fun h => ?_
      rw [coeffFirst_apply, show finSuccEquiv R n P = 0 from h] at hm'
      simp at hm'
    have hdeg := natDegree_le_pairing C l hP (mem_support_iff.1 hm₀)
    have hb : ∀ k, m₀ k ≤ N := fun k =>
      ((m₀.le_degree k).trans (le_totalDegree hm₀)).trans (hN _ (h1 _))
    have hpair : pairing C (Fin.tail w) l (w 0) m₀ ≤
        ((l (w 0)).natAbs + ∑ k, N * (C.a (w 0) (Fin.tail w k)).natAbs : ℕ) := by
      push_cast
      rw [pairing, sub_eq_add_neg, ← sum_neg_distrib]
      refine add_le_add (le_abs_self _) (sum_le_sum fun k _ => ?_)
      refine le_trans (neg_le_abs _) ?_
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb k) (abs_nonneg _)
    have hm'' : m'.sum (fun _ e => e) ≤ N := (le_totalDegree hm').trans (hN _ (h1 a))
    rw [Finsupp.sum_cons]
    omega

lemma bottSamelson_le_restrictTotalDegree {n : ℕ} (w : Fin n → I) :
    ∃ N, bottSamelson (R := R) C l w ≤ restrictTotalDegree (Fin n) R N :=
  (exists_totalDegree_le C l w).imp fun _ h P hP =>
    (mem_restrictTotalDegree _ _ _).2 (h P hP)

lemma fg_bottSamelson [IsNoetherianRing R] (w : Fin n → I) :
    (bottSamelson (R := R) C l w).FG := by
  obtain ⟨N, hN⟩ := bottSamelson_le_restrictTotalDegree (R := R) C l w
  have : Finite {m : Fin n →₀ ℕ | m.sum (fun _ e => e) ≤ N} :=
    ((Finsupp.finite_of_degree_le N).subset fun m hm => hm).to_subtype
  have : Module.Finite R (restrictTotalDegree (Fin n) R N) :=
    Module.Finite.of_basis (basisRestrictSupport R _)
  exact Submodule.FG.of_le (Module.Finite.iff_fg.1 this) hN

section map

variable {S : Type*} [CommRing S] (φ : R →+* S)

lemma map_coeffFirst (a : ℕ) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.map φ (coeffFirst a P) = coeffFirst a (MvPolynomial.map φ P) := by
  ext m
  simp [coeff_map, coeff_coeffFirst]

lemma map_coeff_chart (i : I) (P : MvPolynomial (Fin (n + 1)) R) (d : ℤ) :
    MvPolynomial.map φ ((chart C w l i P).coeff d) =
      (chart C w l i (MvPolynomial.map φ P)).coeff d := by
  set N := (finSuccEquiv R n P).natDegree + (finSuccEquiv S n (MvPolynomial.map φ P)).natDegree + 1
  rw [coeff_chart C w l (N := N) (by omega), coeff_chart C w l (N := N) (by omega), map_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [map_dividedE, map_coeffFirst]

lemma map_cech (i : I) (P : MvPolynomial (Fin (n + 1)) R) (m : Fin n →₀ ℕ) (e : ℕ) :
    φ (cech C w l i P m e) = cech C w l i (MvPolynomial.map φ P) m e := by
  change φ (coeff m _) = coeff m _
  rw [← map_coeff_chart, coeff_map]

lemma map_mem_bottSamelson : ∀ {n : ℕ} (w : Fin n → I) {P : MvPolynomial (Fin n) R},
    P ∈ bottSamelson C l w → MvPolynomial.map φ P ∈ bottSamelson C l w
  | 0, _, _, _ => by simp
  | n + 1, w, P, hP => by
    rw [mem_bottSamelson_succ] at hP ⊢
    refine ⟨fun a => ?_, ?_⟩
    · rw [← map_coeffFirst]
      exact map_mem_bottSamelson _ (hP.1 a)
    · ext m e
      rw [← map_cech, hP.2]
      simp

end map

end Canon.BottSamelson

end
