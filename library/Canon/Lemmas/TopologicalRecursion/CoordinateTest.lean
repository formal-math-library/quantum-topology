/-
The test functions of the coefficients in a coordinate at the origin.
-/
import Canon.Lemmas.TopologicalRecursion.CoordinateCoefficient
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# Coefficients of the invariants as values at test functions

The functional `u ↦` coefficient `m` of `u ds` in the coordinate `ρ` at `0` has as test function
minus the principal part of `ρ^(-m)` at `0`.  So the coefficients of a stable invariant at a point
are its values at these test functions.

## Main results

* `TopologicalRecursion.taylorCoeff_coordTest`.
* `TopologicalRecursion.coordCoeff_testInvariant`: coefficients at one point.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

/-- The test function of the coefficient `m` in the coordinate `ρ`. -/
def coordTest (ρ : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  -principalPart (fun s => (ρ s ^ m)⁻¹) 0 z

variable {ρ : ℂ → ℂ} {b : ℂ}

/-- The test function of a coefficient is analytic away from `0`. -/
theorem analyticAt_coordTest (hρ : AnalyticAt ℂ ρ 0) (m : ℕ) (hb : b ≠ 0) :
    AnalyticAt ℂ (coordTest ρ m) b :=
  (analyticAt_principalPart (hρ.fun_pow m).meromorphicAt.fun_inv hb).neg

/-- Its Taylor coefficients are the coefficients of pure poles. -/
theorem taylorCoeff_coordTest (hρ : AnalyticAt ℂ ρ 0) (m : ℕ) (hb : b ≠ 0) (k : ℕ) :
    taylorCoeff b k (coordTest ρ m) = coordCoeff ρ (fun s => ((s - b) ^ (k + 1))⁻¹) m := by
  classical
  set f : ℂ → ℂ := fun s => (ρ s ^ m)⁻¹ with hfdef
  have hf : MeromorphicAt f 0 := (hρ.fun_pow m).meromorphicAt.fun_inv
  set P := principalPart f 0 with hPdef
  have hPb : AnalyticAt ℂ P b := analyticAt_principalPart hf hb
  have hP0 : MeromorphicAt P 0 := by
    obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hf
    rw [hPdef, funext (principalPart_eq_sum hN)]
    exact MeromorphicAt.fun_sum fun _ _ => (MeromorphicAt.const _ _).div (by fun_prop)
  set F : ℂ → ℂ := fun z => P z / (z - b) ^ (k + 1) with hFdef
  have hF0 : MeromorphicAt F 0 := hP0.fun_div (by fun_prop)
  have hsum : residue F 0 + residue F b = 0 := by
    have h := sum_residue_eq_zero (f := F) (S := {0, b}) (fun p hp => ?_) (fun a ha => ?_) ?_
    · rwa [Finset.sum_pair (Ne.symm hb)] at h
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact (analyticAt_principalPart hf hp.1).fun_div (by fun_prop)
        (pow_ne_zero _ (sub_ne_zero.2 hp.2))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hF0
      · exact hPb.meromorphicAt.fun_div (by fun_prop)
    · have hinv : Tendsto (fun p : ℂ => (p - b)⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded b)
      have h := ((tendsto_principalPart_cocompact hf).mul
        ((hinv.const_mul b).const_add 1)).mul (hinv.pow k)
      simp only [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [(isCompact_singleton (x := b)).compl_mem_cocompact] with p (hp : p ≠ b)
      have := sub_ne_zero.2 hp
      simp only [hFdef, hPdef, inv_pow, pow_succ (p - b) k]
      field_simp
      ring
  have hres : coordCoeff ρ (fun s => ((s - b) ^ (k + 1))⁻¹) m = residue F 0 := by
    obtain ⟨h, hh, he⟩ := exists_eq_principalPart_add hf
    have hh' : AnalyticAt ℂ (fun s => h s / (s - b) ^ (k + 1)) 0 :=
      hh.fun_div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hb.symm))
    refine (residue_congr (g := fun s => F s + h s / (s - b) ^ (k + 1)) ?_).trans
      ((residue_add hF0 hh'.meromorphicAt).trans
        (by rw [residue_eq_zero_of_analyticAt hh', add_zero]))
    filter_upwards [he] with z hz
    rw [hFdef, ← add_div, ← hz, hfdef]
    ring
  have hb' : residue F b = taylorCoeff b k P := residue_div_pow hPb k
  rw [hb'] at hsum
  rw [hres, eq_neg_of_add_eq_zero_left hsum,
    show coordTest ρ m = fun z => (-1) * P z from funext fun z => (neg_one_mul _).symm,
    taylorCoeff_const_mul hPb, neg_one_mul]

/-- The coefficient of a sum of differentials. -/
theorem coordCoeff_add (hρ : AnalyticAt ℂ ρ 0) {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (m : ℕ) :
    coordCoeff ρ (fun s => u s + v s) m = coordCoeff ρ u m + coordCoeff ρ v m := by
  simp only [coordCoeff, add_div]
  exact residue_add (hu.meromorphicAt.fun_div (hρ.fun_pow m).meromorphicAt)
    (hv.meromorphicAt.fun_div (hρ.fun_pow m).meromorphicAt)

/-- The coefficient of a multiple of a differential. -/
theorem coordCoeff_const_mul (hρ : AnalyticAt ℂ ρ 0) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (c : ℂ)
    (m : ℕ) : coordCoeff ρ (fun s => c * u s) m = c * coordCoeff ρ u m := by
  simp only [coordCoeff, mul_div_assoc]
  exact residue_const_mul (hu.meromorphicAt.fun_div (hρ.fun_pow m).meromorphicAt) c

/-- The coefficient depends only on the germ. -/
theorem coordCoeff_congr {u v : ℂ → ℂ} (h : u =ᶠ[𝓝 0] v) (m : ℕ) :
    coordCoeff ρ u m = coordCoeff ρ v m :=
  residue_congr (by filter_upwards [mem_nhdsWithin_of_mem_nhds h] with z hz using by rw [hz])

variable {R : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {u : (ι → ℂ → ℂ) → ℂ}

/-- One free point in a combination of monomials. -/
theorem coordCoeff_of_mem_monomialSpan (hρ : AnalyticAt ℂ ρ 0) (hR0 : (0 : ℂ) ∉ R)
    (hu : u ∈ monomialSpan R Finset.univ) (E : ι → ℂ → ℂ) (i : ι) :
    (∀ p ∉ R, AnalyticAt ℂ (fun q => u (Function.update E i (pointTest q))) p) ∧
      ∀ m, coordCoeff ρ (fun q => u (Function.update E i (pointTest q))) m =
        u (Function.update E i (coordTest ρ m)) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨q, hq, rfl⟩ := hu
    set C := ∏ j ∈ Finset.univ.erase i, taylorCoeff (q j).1 (q j).2 (E j)
    have hval : ∀ e, (∏ j, taylorCoeff (q j).1 (q j).2 (Function.update E i e j)) =
        C * taylorCoeff (q i).1 (q i).2 e := fun e => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        mul_comm]
      refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hb : (q i).1 ∈ R := hq i (Finset.mem_univ i)
    have hev : ∀ p ∉ R, (fun x => ∏ j, taylorCoeff (q j).1 (q j).2
        (Function.update E i (pointTest x) j)) =ᶠ[𝓝 p]
        fun x => C * ((x - (q i).1) ^ ((q i).2 + 1))⁻¹ := fun p hp => by
      filter_upwards [eventually_ne_nhds (ne_of_mem_of_not_mem hb hp).symm] with x hx
      rw [hval, taylorCoeff_pointTest hx]
    have han : ∀ p ∉ R, AnalyticAt ℂ (fun x => ((x - (q i).1) ^ ((q i).2 + 1))⁻¹) p := fun p hp =>
      AnalyticAt.fun_inv (by fun_prop)
        (pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_of_not_mem hb hp).symm))
    refine ⟨fun p hp => (analyticAt_const.fun_mul (han p hp)).congr (hev p hp).symm, fun m => ?_⟩
    beta_reduce
    rw [coordCoeff_congr (hev 0 hR0), coordCoeff_const_mul hρ (han 0 hR0), hval,
      taylorCoeff_coordTest hρ m (ne_of_mem_of_not_mem hb hR0)]
  | zero =>
    refine ⟨fun p _ => analyticAt_const, fun m => ?_⟩
    simp [coordCoeff, residue_eq_zero_of_analyticAt (f := fun _ : ℂ => (0 : ℂ)) analyticAt_const]
  | add u u' _ _ hu hu' =>
    refine ⟨fun p hp => (hu.1 p hp).fun_add (hu'.1 p hp), fun m => ?_⟩
    rw [Pi.add_apply, ← hu.2, ← hu'.2]
    exact coordCoeff_add hρ (hu.1 0 hR0) (hu'.1 0 hR0) m
  | smul c u _ hu =>
    refine ⟨fun p hp => analyticAt_const.fun_mul (hu.1 p hp), fun m => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hu.2]
    exact coordCoeff_const_mul hρ (hu.1 0 hR0) c m

variable {dx dy : ℂ → ℂ} {σ : ℂ → ℂ → ℂ} (hdx : ∀ a ∈ R, AnalyticAt ℂ dx a)
  (hdy : ∀ a ∈ R, AnalyticAt ℂ dy a) (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a))

/-- A test function in front of admissible ones is admissible. -/
theorem IsAdmissible.cons {n : ℕ} {E : Fin n → ℂ → ℂ} (hE : IsAdmissible R E) {e : ℂ → ℂ}
    (he : ∀ b ∈ R, AnalyticAt ℂ e b) : IsAdmissible R (Fin.cons e E : Fin (n + 1) → ℂ → ℂ) :=
  Fin.cases he hE

include hdx hdy hσ in
/-- **Coefficients of an invariant at a point** are its values at the test functions of the
coefficients. -/
theorem coordCoeff_testInvariant (hρ : AnalyticAt ℂ ρ 0) (hR0 : (0 : ℂ) ∉ R) {g n : ℕ}
    (h : 2 ≤ 2 * g + n) {E : Fin n → ℂ → ℂ} (hE : IsAdmissible R E) :
    (∀ p ∉ R, AnalyticAt ℂ
        (fun q => testInvariant dx dy R σ g (n + 1) (Fin.cons (pointTest q) E)) p) ∧
      ∀ m, coordCoeff ρ (fun q => testInvariant dx dy R σ g (n + 1) (Fin.cons (pointTest q) E)) m =
        testInvariant dx dy R σ g (n + 1) (Fin.cons (coordTest ρ m) E) := by
  obtain ⟨u, hu, he⟩ := exists_testInvariant_eq_monomial hdx hdy hσ h
  obtain ⟨h1, h2⟩ := coordCoeff_of_mem_monomialSpan hρ hR0 hu (Fin.cons (coordTest ρ 0) E) 0
  simp only [Fin.update_cons_zero] at h1 h2
  have hev : ∀ p ∉ R, (fun q => testInvariant dx dy R σ g (n + 1) (Fin.cons (pointTest q) E))
      =ᶠ[𝓝 p] fun q => u (Fin.cons (pointTest q) E) := fun p hp => by
    filter_upwards [R.finite_toSet.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact he _ (hE.cons fun b hb => analyticAt_pointTest fun e => hq (e ▸ hb))
  refine ⟨fun p hp => (h1 p hp).congr (hev p hp).symm, fun m => ?_⟩
  rw [coordCoeff_congr (hev 0 hR0), h2,
    he _ (hE.cons fun b hb => analyticAt_coordTest hρ m (ne_of_mem_of_not_mem hb hR0))]

end TopologicalRecursion
