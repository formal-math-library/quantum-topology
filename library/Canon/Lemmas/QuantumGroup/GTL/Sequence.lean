/-
Partial fractions of sequences with a generating polynomial.
-/
import Canon.Analysis.RationalSeries
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sequences annihilated by a polynomial

When `∏_{p ∈ P} (X - p) ^ K` is a generating polynomial of the sequence `c`, the rational series
`∑ c_r u^(-r-1)` is `∑ ((u - p) ^ (l + 1))⁻¹ • part c P K p l`, and a polynomial `f` evaluates on
`c` to `∑ f^(l)(p) / l! • part c P K p l`.
-/

noncomputable section

open Polynomial Finset LinearRecurrence

namespace QuantumGroup.GTL

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} {P : Finset ℂ} {K : ℕ}

/-- Evaluation of a polynomial on a sequence, `X^r` going to the term `c_r`. -/
def evalSeq (c : ℕ → M) : ℂ[X] →ₗ[ℂ] M :=
  Polynomial.lsum fun r => LinearMap.id.smulRight (c r)

/-- Evaluation is the star product. -/
theorem evalSeq_apply (c : ℕ → M) (f : ℂ[X]) : evalSeq c f = starProd f c :=
  rfl

/-- A power of the variable evaluates to the term of the sequence. -/
@[simp]
theorem evalSeq_X_pow (c : ℕ → M) (r : ℕ) : evalSeq c (X ^ r) = c r := by
  simp [evalSeq_apply, starProd, ← monomial_one_right_eq_X_pow, sum_monomial_index]

/-- A generating polynomial annihilates the sequence together with all its multiples. -/
theorem isGeneratingPoly_iff {g : ℂ[X]} :
    IsGeneratingPoly g c ↔ ∀ h : ℂ[X], evalSeq c (h * g) = 0 := by
  refine ⟨fun hg h => ?_, fun h i => h (X ^ i)⟩
  induction h using Polynomial.induction_on' with
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, evalSeq_apply, hg n,
      smul_zero]

/-- Linear maps commute with evaluation. -/
theorem map_evalSeq {N : Type*} [AddCommGroup N] [Module ℂ N] (L : M →ₗ[ℂ] N) (c : ℕ → M)
    (f : ℂ[X]) : L (evalSeq c f) = evalSeq (fun r => L (c r)) f := by
  simp [evalSeq_apply, starProd, Polynomial.sum, map_sum]

/-- The polynomial `∏_{p ∈ P} (X - p) ^ K`. -/
def polesPoly (P : Finset ℂ) (K : ℕ) : ℂ[X] :=
  ∏ p ∈ P, (X - C p) ^ K

/-- The sequence is annihilated by `polesPoly P K` and its multiples. -/
def IsAdapted (c : ℕ → M) (P : Finset ℂ) (K : ℕ) : Prop :=
  ∀ h : ℂ[X], evalSeq c (h * polesPoly P K) = 0

/-- A power of `X - p` divides `f` when the low Taylor coefficients at `p` vanish. -/
theorem X_sub_C_pow_dvd_iff (f : ℂ[X]) (p : ℂ) (K : ℕ) :
    (X - C p) ^ K ∣ f ↔ ∀ n < K, (taylor p f).coeff n = 0 := by
  rw [← map_dvd_iff (taylorEquiv p), ← Polynomial.X_pow_dvd_iff]
  simp [taylorEquiv, taylor_X, taylor_C]

/-- A polynomial with vanishing jets on `P` is a multiple of `polesPoly P K`. -/
theorem polesPoly_dvd {f : ℂ[X]} (h : ∀ p ∈ P, ∀ n < K, (taylor p f).coeff n = 0) :
    polesPoly P K ∣ f := by
  refine Finset.prod_dvd_of_coprime (fun p _ q _ hpq => ?_) fun p hp =>
    (X_sub_C_pow_dvd_iff f p K).2 (h p hp)
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hpq).isUnit).pow

/-- There are polynomials with prescribed jets. -/
theorem exists_interp (P : Finset ℂ) (K : ℕ) {p : ℂ} (hp : p ∈ P) (l : ℕ) :
    ∃ f : ℂ[X], ∀ q ∈ P, ∀ n < K,
      (taylor q f).coeff n = if q = p ∧ n = l then 1 else 0 := by
  classical
  obtain ⟨a, b, hab⟩ : IsCoprime ((X - C p) ^ K) (polesPoly (P.erase p) K) :=
    IsCoprime.prod_right fun q hq =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Finset.ne_of_mem_erase hq).symm).isUnit).pow
  refine ⟨b * polesPoly (P.erase p) K * (X - C p) ^ l, fun q hq n hn => ?_⟩
  rcases eq_or_ne q p with rfl | hne
  · have e : b * polesPoly (P.erase q) K * (X - C q) ^ l =
        (X - C q) ^ l - (X - C q) ^ K * (a * (X - C q) ^ l) := by
      linear_combination (X - C q) ^ l * hab
    rw [e, map_sub, coeff_sub,
      (X_sub_C_pow_dvd_iff _ q K).1 (dvd_mul_right _ _) n hn, sub_zero, taylor_apply]
    simp [coeff_X_pow]
  · rw [if_neg fun h => hne h.1]
    refine (X_sub_C_pow_dvd_iff _ q K).1 ?_ n hn
    exact ((Finset.dvd_prod_of_mem (fun x => (X - C x) ^ K)
      (Finset.mem_erase.2 ⟨hne, hq⟩)).mul_left b).mul_right _

open Classical in
/-- A polynomial whose jets on `P` are zero except the `l`-th one at `p`, which is one. -/
def interp (P : Finset ℂ) (K : ℕ) (p : ℂ) (l : ℕ) : ℂ[X] :=
  if hp : p ∈ P ∧ l < K then (exists_interp P K hp.1 l).choose else 0

/-- The jets of `interp`. -/
theorem taylor_interp {p q : ℂ} (hq : q ∈ P) {n : ℕ} (hn : n < K) (l : ℕ) :
    (taylor q (interp P K p l)).coeff n = if q = p ∧ n = l then 1 else 0 := by
  unfold interp
  split_ifs with hp h h
  · rw [(exists_interp P K hp.1 l).choose_spec q hq n hn, if_pos h]
  · rw [(exists_interp P K hp.1 l).choose_spec q hq n hn, if_neg h]
  · exact absurd ⟨h.1 ▸ hq, h.2 ▸ hn⟩ hp
  · simp

/-- The coefficient of `((u - p) ^ (l + 1))⁻¹` in the series of the sequence. -/
def part (c : ℕ → M) (P : Finset ℂ) (K : ℕ) (p : ℂ) (l : ℕ) : M :=
  evalSeq c (interp P K p l)

/-- Outside `P`, or from `K` on, the parts vanish. -/
theorem part_eq_zero {p : ℂ} {l : ℕ} (h : p ∈ P → K ≤ l) : part c P K p l = 0 := by
  rw [part, interp, dif_neg (fun hp => absurd (h hp.1) (not_le.2 hp.2)), map_zero]

/-- Linear maps send parts to parts. -/
theorem map_part {N : Type*} [AddCommGroup N] [Module ℂ N] (L : M →ₗ[ℂ] N) (p : ℂ) (l : ℕ) :
    L (part c P K p l) = part (fun r => L (c r)) P K p l :=
  map_evalSeq L c _

/-- A linear image of an adapted sequence is adapted. -/
theorem IsAdapted.map {N : Type*} [AddCommGroup N] [Module ℂ N] (hc : IsAdapted c P K)
    (L : M →ₗ[ℂ] N) : IsAdapted (fun r => L (c r)) P K := fun h => by
  rw [← map_evalSeq, hc h, map_zero]

/-- Adaptedness persists when the set and the order grow. -/
theorem IsAdapted.mono (hc : IsAdapted c P K) {P' : Finset ℂ} {K' : ℕ} (hP : P ⊆ P')
    (hK : K ≤ K') : IsAdapted c P' K' := fun h => by
  obtain ⟨g, hg⟩ : polesPoly P K ∣ polesPoly P' K' :=
    (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ hK).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hP)
  rw [hg, mul_left_comm, ← mul_assoc, mul_comm]
  simpa [mul_comm, mul_assoc, mul_left_comm] using hc (h * g)

/-- Polynomials with the same jets on `P` have the same value. -/
theorem IsAdapted.evalSeq_congr (hc : IsAdapted c P K) {f g : ℂ[X]}
    (h : ∀ p ∈ P, ∀ n < K, (taylor p f).coeff n = (taylor p g).coeff n) :
    evalSeq c f = evalSeq c g := by
  obtain ⟨k, hk⟩ := polesPoly_dvd (f := f - g) (P := P) (K := K) fun p hp n hn => by
    rw [map_sub, coeff_sub, h p hp n hn, sub_self]
  rw [← sub_eq_zero, ← map_sub, hk, mul_comm]
  exact hc k

/-- The value of a polynomial is the sum of its jets times the parts. -/
theorem IsAdapted.evalSeq_eq_sum (hc : IsAdapted c P K) (f : ℂ[X]) :
    evalSeq c f = ∑ p ∈ P, ∑ l ∈ range K, (taylor p f).coeff l • part c P K p l := by
  simp only [part, ← map_smul, ← map_sum]
  refine hc.evalSeq_congr fun q hq n hn => ?_
  simp only [map_sum, map_smul, finsetSum_coeff, coeff_smul, taylor_interp hq hn, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq, hq, hn]

/-- The terms of the sequence are determined by the parts. -/
theorem IsAdapted.apply_eq_sum (hc : IsAdapted c P K) (r : ℕ) :
    c r = ∑ p ∈ P, ∑ l ∈ range K, ((r.choose l : ℂ) * p ^ (r - l)) • part c P K p l := by
  rw [← evalSeq_X_pow c r, hc.evalSeq_eq_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
  rw [taylor_apply, X_pow_comp, coeff_X_add_C_pow, mul_comm]

/-- The product of two interpolating polynomials. -/
theorem IsAdapted.evalSeq_interp_mul (hc : IsAdapted c P K) (p q : ℂ) (l m : ℕ) :
    evalSeq c (interp P K p l * interp P K q m) =
      if p = q then part c P K p (l + m) else 0 := by
  have key : ∀ r ∈ P, ∀ n < K, (taylor r (interp P K p l * interp P K q m)).coeff n =
      if r = p ∧ p = q ∧ n = l + m then 1 else 0 := by
    intro r hr n hn
    have hterm : ∀ x ∈ Finset.antidiagonal n,
        (taylor r (interp P K p l)).coeff x.1 * (taylor r (interp P K q m)).coeff x.2 =
          if x = (l, m) then (if r = p ∧ p = q then 1 else 0) else 0 := by
      intro x hx
      have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [taylor_interp hr (by omega : x.1 < K), taylor_interp hr (by omega : x.2 < K)]
      by_cases h1 : x = (l, m)
      · subst h1
        by_cases h2 : r = p
        · subst h2; simp
        · simp [h2]
      · rw [if_neg h1, ite_zero_mul_ite_zero,
          if_neg fun h3 => h1 (Prod.ext h3.1.2 h3.2.2)]
    rw [taylor_mul, coeff_mul, Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ← ite_and]
    exact if_congr (by simp [Finset.HasAntidiagonal.mem_antidiagonal]; tauto) rfl rfl
  split_ifs with hpq
  · refine hc.evalSeq_congr fun r hr n hn => ?_
    rw [key r hr n hn, taylor_interp hr hn]
    exact if_congr (by tauto) rfl rfl
  · rw [← map_zero (evalSeq c)]
    refine hc.evalSeq_congr fun r hr n hn => ?_
    rw [key r hr n hn, if_neg (by tauto)]
    simp

/-- Multiplication by the variable shifts the parts. -/
theorem IsAdapted.evalSeq_X_mul_interp (hc : IsAdapted c P K) {p : ℂ} (hp : p ∈ P) (l : ℕ) :
    evalSeq c (X * interp P K p l) = p • part c P K p l + part c P K p (l + 1) := by
  rw [part, part, ← map_smul, ← map_add]
  refine hc.evalSeq_congr fun q hq n hn => ?_
  rw [taylor_mul, map_add, map_smul, coeff_add, coeff_smul, taylor_X, add_mul, coeff_add,
    coeff_C_mul, taylor_interp hq hn, taylor_interp hq hn, smul_eq_mul]
  cases n with
  | zero =>
    by_cases h : q = p <;> simp [h]
  | succ n =>
    rw [coeff_X_mul, taylor_interp hq (by omega)]
    by_cases h : q = p
    · subst h
      simp [add_comm]
    · simp [h]

/-- The inverse of `w - X` modulo `polesPoly P K`. -/
def resolvent (P : Finset ℂ) (K : ℕ) (w : ℂ) : ℂ[X] :=
  ∑ p ∈ P, ∑ l ∈ range K, ((w - p) ^ (l + 1))⁻¹ • interp P K p l

/-- The value of the inverse of `w - X` is the partial fraction. -/
theorem evalSeq_resolvent (c : ℕ → M) (w : ℂ) : evalSeq c (resolvent P K w) =
    ∑ p ∈ P, ∑ l ∈ range K, ((w - p) ^ (l + 1))⁻¹ • part c P K p l := by
  simp [resolvent, part, map_sum]

/-- The inverse of `w - X` is one. -/
theorem IsAdapted.evalSeq_resolvent_mul (hc : IsAdapted c P K) {w : ℂ} (hw : w ∉ P) (h : ℂ[X]) :
    evalSeq c (resolvent P K w * (C w - X) * h) = evalSeq c h := by
  obtain ⟨k, hk⟩ := polesPoly_dvd (f := resolvent P K w * (C w - X) - 1) (P := P) (K := K) <| by
    intro q hq n hn
    have hres : ∀ m < K, (taylor q (resolvent P K w)).coeff m = ((w - q) ^ (m + 1))⁻¹ := by
      intro m hm
      simp only [resolvent, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul,
        taylor_interp hq hm, mul_ite, mul_one, mul_zero, ite_and]
      simp [Finset.sum_ite_eq, hq, hm]
    have hwq : w - q ≠ 0 := sub_ne_zero.2 fun he => hw (he ▸ hq)
    rw [map_sub, coeff_sub, taylor_mul, map_sub, taylor_C, taylor_X, taylor_one,
      show C w - (X + C q) = C (w - q) - X by rw [map_sub]; ring, mul_sub, coeff_sub, coeff_mul_C]
    cases n with
    | zero =>
      rw [mul_coeff_zero, coeff_X_zero, coeff_C_zero, hres 0 hn]
      field_simp
      simp
    | succ n =>
      rw [coeff_mul_X, hres n (by omega), hres (n + 1) hn, coeff_C, if_neg n.succ_ne_zero]
      field_simp
      ring
  rw [← sub_eq_zero, ← map_sub,
    show resolvent P K w * (C w - X) * h - h = (h * k) * polesPoly P K by
      linear_combination h * hk]
  exact hc _

/-- The value of the rational series is its partial fraction. -/
theorem IsAdapted.value_eq (hc : IsAdapted c P K) {w : ℂ} (hw : w ∉ P) :
    RationalSeries.value c w = evalSeq c (resolvent P K w) := by
  have hgp : IsGeneratingPoly (polesPoly P K) c := isGeneratingPoly_iff.2 hc
  have hne : (polesPoly P K).eval w ≠ 0 := by
    simp only [polesPoly, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (sub_ne_zero.2 fun he => hw (he ▸ hp))
  have hex : ∃ g : ℂ[X], IsGeneratingPoly g c ∧ g.eval w ≠ 0 := ⟨_, hgp, hne⟩
  rw [RationalSeries.value, dif_pos hex]
  obtain ⟨hg, hgw⟩ := hex.choose_spec
  set g := hex.choose
  set R : ℂ[X] := g.sum fun k a => a • ∑ r ∈ range k, w ^ (k - 1 - r) • X ^ r with hR
  have hnum : RationalSeries.numerator c g w = evalSeq c R := by
    simp [RationalSeries.numerator, hR, Polynomial.sum, map_sum]
  have hgeom : R * (C w - X) = C (g.eval w) - g := by
    have hsum : C (g.eval w) - g = ∑ k ∈ g.support,
        (C (g.coeff k * w ^ k) - monomial k (g.coeff k)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, ← g.as_sum_support, eval_eq_sum, Polynomial.sum]
    rw [hsum, hR, Polynomial.sum, Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Finset.sum_congr rfl (fun r _ => show w ^ (k - 1 - r) • (X : ℂ[X]) ^ r =
      X ^ r * C w ^ (k - 1 - r) by rw [smul_eq_C_mul, map_pow, mul_comm]),
      ← neg_sub X (C w), mul_neg, geom_sum₂_mul, smul_eq_C_mul, ← C_mul_X_pow_eq_monomial,
      map_mul, map_pow]
    ring
  have hzero : evalSeq c (resolvent P K w * g) = 0 := isGeneratingPoly_iff.1 hg _
  rw [hnum, ← hc.evalSeq_resolvent_mul hw R,
    show resolvent P K w * (C w - X) * R =
      g.eval w • resolvent P K w - resolvent P K w * g by
        rw [smul_eq_C_mul]; linear_combination resolvent P K w * hgeom,
    map_sub, hzero, sub_zero, map_smul, inv_smul_smul₀ hgw]

/-- The poles lie in `P`. -/
theorem IsAdapted.poles_subset (hc : IsAdapted c P K) : RationalSeries.poles c ⊆ P := by
  intro a ha
  by_contra h
  have := ha _ (isGeneratingPoly_iff.2 hc)
  simp only [polesPoly, eval_prod, eval_pow, eval_sub, eval_X, eval_C] at this
  obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.1 this
  exact h (sub_eq_zero.1 (pow_eq_zero_iff'.1 hp0).1 ▸ hp)

/-- The parts at a point that is not a pole vanish. -/
theorem IsAdapted.part_eq_zero_of_notMem (hc : IsAdapted c P K) {p : ℂ}
    (hp : p ∉ RationalSeries.poles c) (l : ℕ) : part c P K p l = 0 := by
  classical
  by_cases hpl : p ∈ P ∧ l < K
  swap
  · exact part_eq_zero fun h => not_lt.1 fun hl => hpl ⟨h, hl⟩
  obtain ⟨g, hg, hgp⟩ : ∃ g : ℂ[X], IsGeneratingPoly g c ∧ g.eval p ≠ 0 := by
    simpa [RationalSeries.poles] using hp
  obtain ⟨a, b, hab⟩ : IsCoprime g ((X - C p) ^ K) :=
    ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ g ((X - C p) ^ K)).2 fun z => by
      by_cases hz : z = p
      · subst hz; exact Or.inl (by simpa using hgp)
      · exact Or.inr (by simp [sub_eq_zero, hz]))
  rw [part, ← isGeneratingPoly_iff.1 hg (a * interp P K p l)]
  refine hc.evalSeq_congr fun q hq n hn => ?_
  by_cases hqp : q = p
  · subst hqp
    rw [show a * interp P K q l * g = interp P K q l - (X - C q) ^ K * (b * interp P K q l) by
        linear_combination interp P K q l * hab, map_sub, coeff_sub,
      (X_sub_C_pow_dvd_iff _ q K).1 (dvd_mul_right _ _) n hn, sub_zero]
  · rw [taylor_interp hq hn, if_neg fun h => hqp h.1, taylor_mul, taylor_mul, coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [coeff_mul, Finset.sum_eq_zero fun y hy => ?_, zero_mul]
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    rw [taylor_interp hq (by omega : y.2 < K), if_neg (fun h => hqp h.1), mul_zero]

/-- A sequence with a nonzero generating polynomial is adapted to its set of poles. -/
theorem exists_isAdapted (hc : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) :
    ∃ (P : Finset ℂ) (K : ℕ), IsAdapted c P K ∧ (P : Set ℂ) = RationalSeries.poles c := by
  classical
  obtain ⟨g, hg0, hg⟩ := hc
  have hdvd : g ∣ polesPoly g.roots.toFinset g.natDegree := by
    have h1 : (g.roots.map fun a => X - C a).prod ∣ polesPoly g.roots.toFinset g.natDegree := by
      rw [Finset.prod_multiset_map_count]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
        pow_dvd_pow _ ((Multiset.count_le_card _ _).trans g.card_roots')
    refine Eq.subst (motive := fun f => f ∣ polesPoly g.roots.toFinset g.natDegree)
      (IsAlgClosed.splits g).eq_prod_roots.symm ?_
    exact (C_mul_dvd (leadingCoeff_ne_zero.2 hg0)).2 h1
  obtain ⟨k, hk⟩ := hdvd
  have had : IsAdapted c g.roots.toFinset g.natDegree := fun h => by
    rw [hk, mul_comm g k, ← mul_assoc]
    exact isGeneratingPoly_iff.1 hg _
  set Q := g.roots.toFinset.filter (· ∈ RationalSeries.poles c)
  refine ⟨Q, g.natDegree, fun h => ?_, ?_⟩
  · rw [had.evalSeq_eq_sum]
    refine sum_eq_zero fun p hp => sum_eq_zero fun l hl => ?_
    by_cases hpole : p ∈ RationalSeries.poles c
    · have hQ : p ∈ Q := mem_filter.2 ⟨hp, hpole⟩
      rw [(X_sub_C_pow_dvd_iff _ p g.natDegree).1 (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem (fun x => (X - C x) ^ g.natDegree) hQ) h :
          (X - C p) ^ g.natDegree ∣ h * polesPoly Q g.natDegree) l (mem_range.1 hl), zero_smul]
    · rw [had.part_eq_zero_of_notMem hpole l, smul_zero]
  · ext a
    simp only [Q, coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun ha => had.poles_subset ha

end QuantumGroup.GTL
