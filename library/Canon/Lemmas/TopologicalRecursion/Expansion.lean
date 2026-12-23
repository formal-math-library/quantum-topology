/-
Expansions at a ramification point with coefficients that are products of Taylor coefficients of
test functions.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Expansions in test functions

A test function is a function analytic at the ramification points; the test function of a point
`p` is `z ↦ (p - z)⁻¹`, whose Taylor coefficient of order `k` at `a` is `((p - a) ^ (k + 1))⁻¹`.
A linear functional on the functions `p ↦ ((p - a) ^ (k + 1))⁻¹` is a test function too, by its
value at `p ↦ (p - z)⁻¹`.

A function `F z E` of `z` and of test functions `E i` has an expansion at `a` on a set `J` of
indices when, up to every power of `z - a`, it is a finite sum of functions meromorphic at `a`
times products of one Taylor coefficient of each `E i`, `i ∈ J`.  Its residue at `a` is then such
a finite sum.  These functions are closed under sums, under products for disjoint sets of indices,
and contain the values of the test functions and of their derivatives along analytic curves.

## Main definitions

* `TopologicalRecursion.pointTest`, `TopologicalRecursion.taylorCoeff`.
* `TopologicalRecursion.monomialSpan R J`, `TopologicalRecursion.HasExpansion R a J F`.

## Main results

* `TopologicalRecursion.taylorCoeff_pointTest`.
* `TopologicalRecursion.HasExpansion.exists_residue_eq`.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology Nat

/-! ### Taylor coefficients -/

/-- The test function of the point `p`. -/
def pointTest (p z : ℂ) : ℂ :=
  (p - z)⁻¹

/-- The Taylor coefficient of order `k` of `e` at `a`. -/
def taylorCoeff (a : ℂ) (k : ℕ) (e : ℂ → ℂ) : ℂ :=
  iteratedDeriv k e a / k !

variable {a b p : ℂ} {e f : ℂ → ℂ}

/-- The constant Taylor coefficient is the value. -/
theorem taylorCoeff_zero (a : ℂ) (e : ℂ → ℂ) : taylorCoeff a 0 e = e a := by
  simp [taylorCoeff]

/-- The test function of a point is analytic away from it. -/
theorem analyticAt_pointTest (h : p ≠ a) : AnalyticAt ℂ (pointTest p) a :=
  (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.2 h)

/-- The slope of an analytic function is analytic. -/
theorem analyticAt_dslope_self (h : AnalyticAt ℂ e a) : AnalyticAt ℂ (dslope e a) a := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, hs.has_fpower_series_dslope_fslope⟩

/-- The Taylor coefficients of the slope. -/
theorem taylorCoeff_dslope (h : AnalyticAt ℂ e a) (k : ℕ) :
    taylorCoeff a k (dslope e a) = taylorCoeff a (k + 1) e := by
  have h1 := residue_div_pow (analyticAt_dslope_self h) k
  have h2 := (hasCircleResidue_div_pow h (k + 1)).add
    ((hasCircleResidue_pow_inv a (k + 1 + 1)).const_mul (-e a))
  rw [if_neg (by omega), mul_zero, add_zero] at h2
  rw [taylorCoeff, ← h1, taylorCoeff, ← h2.residue_eq]
  refine residue_congr ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  have hz' := sub_ne_zero.2 hz
  rw [dslope_of_ne _ hz, slope_def_field]
  field_simp
  ring

/-- Taylor's formula with remainder. -/
theorem exists_eq_sum_taylorCoeff (h : AnalyticAt ℂ e a) (N : ℕ) :
    ∃ r, AnalyticAt ℂ r a ∧ ∀ z,
      e z = ∑ k ∈ Finset.range N, taylorCoeff a k e * (z - a) ^ k + (z - a) ^ N * r z := by
  induction N generalizing e with
  | zero => exact ⟨e, h, fun z => by simp⟩
  | succ N ih =>
    obtain ⟨r, hr, he⟩ := ih (analyticAt_dslope_self h)
    refine ⟨r, hr, fun z => ?_⟩
    have h1 : e z = e a + (z - a) * dslope e a z := by
      rw [← smul_eq_mul, sub_smul_dslope]
      ring
    rw [h1, he z, Finset.sum_range_succ', taylorCoeff_zero, mul_add, Finset.mul_sum]
    simp only [← taylorCoeff_dslope h, pow_zero, mul_one, pow_succ']
    rw [show ∑ k ∈ Finset.range N, (z - a) * (taylorCoeff a k (dslope e a) * (z - a) ^ k) =
      ∑ k ∈ Finset.range N, taylorCoeff a k (dslope e a) * ((z - a) * (z - a) ^ k) from
      Finset.sum_congr rfl fun k _ => by ring]
    ring

/-- The Taylor coefficients depend only on the germ. -/
theorem taylorCoeff_congr (h : e =ᶠ[𝓝 a] f) (k : ℕ) : taylorCoeff a k e = taylorCoeff a k f := by
  rw [taylorCoeff, taylorCoeff, h.iteratedDeriv_eq k]

/-- A constant factor passes to the Taylor coefficients. -/
theorem taylorCoeff_const_mul (he : AnalyticAt ℂ e a) (c : ℂ) (k : ℕ) :
    taylorCoeff a k (fun z => c * e z) = c * taylorCoeff a k e := by
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_const_mul _ he.contDiffAt]
  ring

/-- The Taylor coefficients of the test function of a point. -/
theorem taylorCoeff_pointTest (h : p ≠ a) (k : ℕ) :
    taylorCoeff a k (pointTest p) = ((p - a) ^ (k + 1))⁻¹ := by
  induction k with
  | zero => simp [taylorCoeff_zero, pointTest]
  | succ k ih =>
    have hev : dslope (pointTest p) a =ᶠ[𝓝 a] fun z => (p - a)⁻¹ * pointTest p z := by
      filter_upwards [eventually_ne_nhds h.symm] with z hz
      have h1 := sub_ne_zero.2 h
      have h2 : p - z ≠ 0 := sub_ne_zero.2 hz.symm
      rcases eq_or_ne z a with rfl | hza
      · have hd : HasDerivAt (pointTest p) (-(-1) / (p - z) ^ 2) z :=
          ((hasDerivAt_id z).const_sub p).fun_inv h2
        simp only [dslope_same, hd.deriv, pointTest]
        field_simp
      · have h3 := sub_ne_zero.2 hza
        simp only [dslope_of_ne _ hza, slope_def_field, pointTest]
        field_simp
        ring
    rw [← taylorCoeff_dslope (analyticAt_pointTest h), taylorCoeff_congr hev,
      taylorCoeff_const_mul (analyticAt_pointTest h), ih, ← mul_inv, ← pow_succ']

/-! ### Expansions -/

variable {ι ι' : Type*} {R : Finset ℂ} {J K : Finset ι}
  {F G : ℂ → (ι → ℂ → ℂ) → ℂ} {τ : ℂ → ℂ}

/-- Every test function is analytic at every point of `R`. -/
def IsAdmissible (R : Finset ℂ) (E : ι → ℂ → ℂ) : Prop :=
  ∀ i, ∀ b ∈ R, AnalyticAt ℂ (E i) b

/-- The span of the products of one Taylor coefficient at a point of `R` of each `E i`, `i ∈ J`. -/
def monomialSpan (R : Finset ℂ) (J : Finset ι) : Submodule ℂ ((ι → ℂ → ℂ) → ℂ) :=
  Submodule.span ℂ {u | ∃ q : ι → ℂ × ℕ, (∀ i ∈ J, (q i).1 ∈ R) ∧
    u = fun E => ∏ i ∈ J, taylorCoeff (q i).1 (q i).2 (E i)}

/-- The finite sums of functions meromorphic at `a` times elements of `monomialSpan R J`. -/
def termSpan (R : Finset ℂ) (a : ℂ) (J : Finset ι) : Submodule ℂ (ℂ → (ι → ℂ → ℂ) → ℂ) :=
  Submodule.span ℂ {P | ∃ (c : ℂ → ℂ) (u : (ι → ℂ → ℂ) → ℂ),
    MeromorphicAt c a ∧ u ∈ monomialSpan R J ∧ P = fun z E => c z * u E}

/-- Up to every power of `z - a` the function `F z E` is in `termSpan R a J`. -/
def HasExpansion (R : Finset ℂ) (a : ℂ) (J : Finset ι) (F : ℂ → (ι → ℂ → ℂ) → ℂ) : Prop :=
  ∀ N : ℕ, ∃ P ∈ termSpan R a J, ∀ E, IsAdmissible R E → ∃ r, AnalyticAt ℂ r a ∧
    ∀ᶠ z in 𝓝[≠] a, F z E = P z E + (z - a) ^ N * r z

/-- The constant `1` is the empty product. -/
theorem one_mem_monomialSpan : (1 : (ι → ℂ → ℂ) → ℂ) ∈ monomialSpan R ∅ :=
  Submodule.subset_span ⟨fun _ => (0, 0), by simp, by funext E; simp⟩

/-- Products of monomials on disjoint sets of indices are monomials. -/
theorem mul_mem_monomialSpan [DecidableEq ι] (hJK : Disjoint J K) {u v : (ι → ℂ → ℂ) → ℂ}
    (hu : u ∈ monomialSpan R J) (hv : v ∈ monomialSpan R K) :
    u * v ∈ monomialSpan R (J ∪ K) := by
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨q, hq, rfl⟩ := hu
    obtain ⟨q', hq', rfl⟩ := hv
    refine Submodule.subset_span ⟨J.piecewise q q', fun i hi => ?_, funext fun E => ?_⟩
    · rcases Finset.mem_union.1 hi with h | h
      · simp [h, hq i h]
      · simp [Finset.disjoint_right.1 hJK h, hq' i h]
    · rw [Finset.prod_union hJK, Pi.mul_apply]
      congr 1 <;> refine Finset.prod_congr rfl fun i hi => ?_
      · simp [hi]
      · simp [Finset.disjoint_right.1 hJK hi]
  | zero_left v _ => simp
  | zero_right u _ => simp
  | add_left u₁ u₂ v _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right u v₁ v₂ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left c u v _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | smul_right c u v _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

/-- A function meromorphic at `a` times a monomial is a term. -/
theorem mem_termSpan {c : ℂ → ℂ} {u : (ι → ℂ → ℂ) → ℂ} (hc : MeromorphicAt c a)
    (hu : u ∈ monomialSpan R J) : (fun z E => c z * u E) ∈ termSpan R a J :=
  Submodule.subset_span ⟨c, u, hc, hu, rfl⟩

/-- Products of terms on disjoint sets of indices are terms. -/
theorem mul_mem_termSpan [DecidableEq ι] (hJK : Disjoint J K) {P Q : ℂ → (ι → ℂ → ℂ) → ℂ}
    (hP : P ∈ termSpan R a J) (hQ : Q ∈ termSpan R a K) : P * Q ∈ termSpan R a (J ∪ K) := by
  induction hP, hQ using Submodule.span_induction₂ with
  | mem_mem P Q hP hQ =>
    obtain ⟨c, u, hc, hu, rfl⟩ := hP
    obtain ⟨d, v, hd, hv, rfl⟩ := hQ
    convert mem_termSpan (hc.mul hd) (mul_mem_monomialSpan hJK hu hv) using 1
    funext z E
    simp only [Pi.mul_apply]
    ring
  | zero_left Q _ => simp
  | zero_right P _ => simp
  | add_left P₁ P₂ Q _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right P Q₁ Q₂ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left c P Q _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | smul_right c P Q _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

/-- A term is meromorphic at `a`, of bounded order. -/
theorem exists_pole_bound {P : ℂ → (ι → ℂ → ℂ) → ℂ} (hP : P ∈ termSpan R a J) :
    ∃ m : ℕ, ∀ E, AnalyticAt ℂ (fun z => (z - a) ^ m * P z E) a := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨c, u, ⟨m, hm⟩, -, rfl⟩ := hP
    exact ⟨m, fun E => ((show AnalyticAt ℂ (fun z => (z - a) ^ m * c z) a from hm).mul
      (analyticAt_const (v := u E))).congr (Eventually.of_forall fun z => by simp [mul_assoc])⟩
  | zero => exact ⟨0, fun E => by simpa using analyticAt_const⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨m, hm⟩ := hP
    obtain ⟨n, hn⟩ := hQ
    have hpow : ∀ j : ℕ, AnalyticAt ℂ (fun z => (z - a) ^ j) a := fun j =>
      (analyticAt_id.sub analyticAt_const).pow j
    exact ⟨m + n, fun E => (((hpow n).mul (hm E)).add ((hpow m).mul (hn E))).congr
      (Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.mul_apply, pow_add]; ring)⟩
  | smul c P _ hP =>
    obtain ⟨m, hm⟩ := hP
    exact ⟨m, fun E => ((analyticAt_const (v := c)).mul (hm E)).congr
      (Eventually.of_forall fun z => by simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring)⟩

/-- A function with an expansion has a bounded order of pole. -/
theorem HasExpansion.exists_pole_bound (hF : HasExpansion R a J F) :
    ∃ m : ℕ, ∀ E, IsAdmissible R E → ∃ r, AnalyticAt ℂ r a ∧
      ∀ᶠ z in 𝓝[≠] a, (z - a) ^ m * F z E = r z := by
  obtain ⟨P, hP, hFP⟩ := hF 0
  obtain ⟨m, hm⟩ := TopologicalRecursion.exists_pole_bound hP
  refine ⟨m, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := hFP E hE
  refine ⟨fun z => (z - a) ^ m * P z E + (z - a) ^ m * r z,
    (hm E).add (((analyticAt_id.sub analyticAt_const).pow m).mul hr), ?_⟩
  filter_upwards [he] with z hz
  rw [hz, pow_zero, one_mul, mul_add]

/-- Only the values near `a`, away from `a`, at admissible test functions matter. -/
theorem HasExpansion.congr (hF : HasExpansion R a J F)
    (h : ∀ E, IsAdmissible R E → ∀ᶠ z in 𝓝[≠] a, G z E = F z E) : HasExpansion R a J G := by
  intro N
  obtain ⟨P, hP, hFP⟩ := hF N
  refine ⟨P, hP, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := hFP E hE
  exact ⟨r, hr, by filter_upwards [he, h E hE] with z h1 h2; rw [h2, h1]⟩

/-- A term has an expansion. -/
theorem hasExpansion_of_mem_termSpan (hF : F ∈ termSpan R a J) : HasExpansion R a J F :=
  fun _ => ⟨F, hF, fun _ _ => ⟨0, analyticAt_const, Eventually.of_forall fun z => by simp⟩⟩

/-- A function of `z` alone that is meromorphic at `a` has an expansion. -/
theorem hasExpansion_meromorphicAt {c : ℂ → ℂ} (hc : MeromorphicAt c a) :
    HasExpansion R a ∅ fun z (_ : ι → ℂ → ℂ) => c z :=
  (hasExpansion_of_mem_termSpan (mem_termSpan hc one_mem_monomialSpan)).congr fun E _ =>
    Eventually.of_forall fun z => by simp

/-- Sums. -/
theorem HasExpansion.add (hF : HasExpansion R a J F) (hG : HasExpansion R a J G) :
    HasExpansion R a J fun z E => F z E + G z E := by
  intro N
  obtain ⟨P, hP, hFP⟩ := hF N
  obtain ⟨Q, hQ, hGQ⟩ := hG N
  refine ⟨P + Q, add_mem hP hQ, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := hFP E hE
  obtain ⟨s, hs, he'⟩ := hGQ E hE
  refine ⟨fun z => r z + s z, hr.add hs, ?_⟩
  filter_upwards [he, he'] with z h1 h2
  rw [h1, h2]
  simp only [Pi.add_apply]
  ring

/-- Constant multiples. -/
theorem HasExpansion.const_mul (c : ℂ) (hF : HasExpansion R a J F) :
    HasExpansion R a J fun z E => c * F z E := by
  intro N
  obtain ⟨P, hP, hFP⟩ := hF N
  refine ⟨c • P, Submodule.smul_mem _ c hP, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := hFP E hE
  refine ⟨fun z => c * r z, analyticAt_const.mul hr, ?_⟩
  filter_upwards [he] with z h1
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Zero. -/
theorem hasExpansion_zero : HasExpansion R a J fun _ (_ : ι → ℂ → ℂ) => (0 : ℂ) :=
  hasExpansion_of_mem_termSpan (Submodule.zero_mem _)

/-- Finite sums. -/
theorem HasExpansion.sum {κ : Type*} (s : Finset κ) {Fs : κ → ℂ → (ι → ℂ → ℂ) → ℂ}
    (h : ∀ x ∈ s, HasExpansion R a J (Fs x)) :
    HasExpansion R a J fun z E => ∑ x ∈ s, Fs x z E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasExpansion_zero
  | insert x s hx ih =>
    simpa [Finset.sum_insert hx] using
      (h x (Finset.mem_insert_self x s)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- Products on disjoint sets of indices. -/
theorem HasExpansion.mul [DecidableEq ι] (hJK : Disjoint J K) (hF : HasExpansion R a J F)
    (hG : HasExpansion R a K G) : HasExpansion R a (J ∪ K) fun z E => F z E * G z E := by
  intro N
  obtain ⟨m, hm⟩ := hF.exists_pole_bound
  obtain ⟨n, hn⟩ := hG.exists_pole_bound
  obtain ⟨P, hP, hFP⟩ := hF (N + n)
  obtain ⟨Q, hQ, hGQ⟩ := hG (N + m)
  refine ⟨P * Q, mul_mem_termSpan hJK hP hQ, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := hFP E hE
  obtain ⟨s, hs, he'⟩ := hGQ E hE
  obtain ⟨u, hu, hu'⟩ := hm E hE
  obtain ⟨v, hv, hv'⟩ := hn E hE
  refine ⟨fun z => r z * v z + u z * s z - (z - a) ^ (N + m + n) * r z * s z,
    ((hr.mul hv).add (hu.mul hs)).sub
      ((((analyticAt_id.sub analyticAt_const).pow _).mul hr).mul hs), ?_⟩
  filter_upwards [he, he', hu', hv'] with z h1 h2 h3 h4
  rw [← h3, ← h4, Pi.mul_apply, Pi.mul_apply, eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm,
    pow_add, pow_add, pow_add]
  ring

/-- Finite products on disjoint sets of indices. -/
theorem HasExpansion.prod [DecidableEq ι] (s : Finset ι') {Js : ι' → Finset ι}
    {Fs : ι' → ℂ → (ι → ℂ → ℂ) → ℂ} (hd : (s : Set ι').PairwiseDisjoint Js)
    (h : ∀ x ∈ s, HasExpansion R a (Js x) (Fs x)) :
    HasExpansion R a (s.biUnion Js) fun z E => ∏ x ∈ s, Fs x z E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasExpansion_meromorphicAt (R := R) (ι := ι) (MeromorphicAt.const 1 a)
  | insert x s hx ih =>
    simp only [Finset.prod_insert hx, Finset.biUnion_insert]
    refine HasExpansion.mul ?_ (h x (Finset.mem_insert_self x s))
      (ih (hd.subset (Finset.coe_subset.2 (Finset.subset_insert x s)))
        fun y hy => h y (Finset.mem_insert_of_mem hy))
    exact (Finset.disjoint_biUnion_right _ _ _).2 fun y hy => hd (Finset.mem_insert_self x s)
      (Finset.mem_insert_of_mem hy) (ne_of_mem_of_not_mem hy hx).symm

/-- **Residues**: the residue of a function with an expansion is a finite combination of
monomials. -/
theorem HasExpansion.exists_residue_eq (hF : HasExpansion R a J F) :
    ∃ u ∈ monomialSpan R J, ∀ E, IsAdmissible R E →
      MeromorphicAt (fun z => F z E) a ∧ residue (fun z => F z E) a = u E := by
  obtain ⟨P, hP, hFP⟩ := hF 0
  obtain ⟨u, hu, hPu⟩ : ∃ u ∈ monomialSpan R J, ∀ E,
      MeromorphicAt (fun z => P z E) a ∧ residue (fun z => P z E) a = u E := by
    clear hFP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨c, u, hc, hu, rfl⟩ := hP
      exact ⟨residue c a • u, Submodule.smul_mem _ _ hu, fun E => ⟨hc.mul (MeromorphicAt.const _ _),
        residue_mul_const hc (u E)⟩⟩
    | zero => exact ⟨0, zero_mem _, fun E => ⟨MeromorphicAt.const 0 a,
        residue_eq_zero_of_analyticAt analyticAt_const⟩⟩
    | add P Q _ _ hP hQ =>
      obtain ⟨u, hu, hPu⟩ := hP
      obtain ⟨v, hv, hQv⟩ := hQ
      exact ⟨u + v, add_mem hu hv, fun E => ⟨(hPu E).1.add (hQv E).1,
        (residue_add (hPu E).1 (hQv E).1).trans (congrArg₂ (· + ·) (hPu E).2 (hQv E).2)⟩⟩
    | smul c P _ hP =>
      obtain ⟨u, hu, hPu⟩ := hP
      exact ⟨c • u, Submodule.smul_mem _ _ hu, fun E => ⟨(MeromorphicAt.const c a).mul (hPu E).1,
        (residue_const_mul (hPu E).1 c).trans (congrArg (c * ·) (hPu E).2)⟩⟩
  refine ⟨u, hu, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := hFP E hE
  have he' : (fun z => P z E + r z) =ᶠ[𝓝[≠] a] fun z => F z E := by
    filter_upwards [he] with z hz
    rw [hz, pow_zero, one_mul]
  exact ⟨((hPu E).1.add hr.meromorphicAt).congr he', (residue_congr he').symm.trans
    (by rw [residue_add (hPu E).1 hr.meromorphicAt, residue_eq_zero_of_analyticAt hr, add_zero,
      (hPu E).2])⟩

/-! ### Basic expansions -/

/-- A Taylor coefficient of one test function. -/
theorem hasExpansion_taylorCoeff (i : ι) (hb : b ∈ R) (k : ℕ) :
    HasExpansion R a {i} fun _ E => taylorCoeff b k (E i) :=
  (hasExpansion_of_mem_termSpan (mem_termSpan (MeromorphicAt.const 1 a)
    (u := fun E => ∏ j ∈ ({i} : Finset ι), taylorCoeff b k (E j))
      (Submodule.subset_span ⟨fun _ => (b, k), fun _ _ => hb, rfl⟩))).congr
    fun E _ => Eventually.of_forall fun z => by simp

/-- A Taylor coefficient of the test function of a point moving along an analytic curve. -/
theorem hasExpansion_taylorCoeff_pointTest (hτ : AnalyticAt ℂ τ a)
    (h : ∀ᶠ z in 𝓝[≠] a, τ z ∉ R) (hb : b ∈ R) (k : ℕ) :
    HasExpansion R a ∅ fun z (_ : ι → ℂ → ℂ) => taylorCoeff b k (pointTest (τ z)) :=
  (hasExpansion_meromorphicAt (c := fun z => ((τ z - b) ^ (k + 1))⁻¹) (by fun_prop)).congr
    fun _ _ => by
    filter_upwards [h] with z hz
    exact taylorCoeff_pointTest (fun e : τ z = b => hz (e ▸ hb)) k

/-- The value of a test function along an analytic curve through `a`. -/
theorem hasExpansion_apply (i : ι) (ha : a ∈ R) (hτ : AnalyticAt ℂ τ a) (hτa : τ a = a) :
    HasExpansion R a {i} fun z E => E i (τ z) := by
  intro N
  have hP : (∑ k ∈ Finset.range N, fun z (E : ι → ℂ → ℂ) =>
      (τ z - a) ^ k * ∏ j ∈ ({i} : Finset ι), taylorCoeff a k (E j)) ∈ termSpan R a {i} :=
    sum_mem fun k _ => mem_termSpan
      (c := fun z => (τ z - a) ^ k) (by fun_prop)
      (Submodule.subset_span ⟨fun _ => (a, k), fun _ _ => ha, rfl⟩)
  refine ⟨_, hP, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := exists_eq_sum_taylorCoeff (hE i a ha) N
  have hd : AnalyticAt ℂ (dslope τ a) a := analyticAt_dslope_self hτ
  refine ⟨fun z => dslope τ a z ^ N * r (τ z),
    (hd.pow N).mul (AnalyticAt.fun_comp (by rwa [hτa]) hτ), Eventually.of_forall fun z => ?_⟩
  have e : τ z - a = (z - a) * dslope τ a z := by
    rw [← smul_eq_mul, sub_smul_dslope, hτa]
  have e' : (τ z - a) ^ N = (z - a) ^ N * dslope τ a z ^ N := by rw [e, mul_pow]
  beta_reduce
  rw [he (τ z), e']
  simp only [Finset.sum_apply, Finset.prod_singleton, mul_comm (taylorCoeff a _ _)]
  ring

/-- The derivative of a test function along an analytic curve through `a`. -/
theorem hasExpansion_deriv (i : ι) (ha : a ∈ R) (hτ : AnalyticAt ℂ τ a) (hτa : τ a = a) :
    HasExpansion R a {i} fun z E => deriv (E i) (τ z) := by
  intro N
  have hP : (∑ k ∈ Finset.range N, fun z (E : ι → ℂ → ℂ) =>
      ((k : ℂ) + 1) * (τ z - a) ^ k * ∏ j ∈ ({i} : Finset ι), taylorCoeff a (k + 1) (E j)) ∈
        termSpan R a {i} :=
    sum_mem fun k _ => mem_termSpan
      (c := fun z => ((k : ℂ) + 1) * (τ z - a) ^ k) (by fun_prop)
      (Submodule.subset_span ⟨fun _ => (a, k + 1), fun _ _ => ha, rfl⟩)
  refine ⟨_, hP, fun E hE => ?_⟩
  obtain ⟨r, hr, he⟩ := exists_eq_sum_taylorCoeff (hE i a ha) (N + 1)
  have hd : AnalyticAt ℂ (dslope τ a) a := analyticAt_dslope_self hτ
  set s : ℂ → ℂ := fun w => ((N : ℂ) + 1) * r w + (w - a) * deriv r w with hs
  have hsan : AnalyticAt ℂ s a :=
    (analyticAt_const.mul hr).add ((analyticAt_id.sub analyticAt_const).mul hr.deriv)
  refine ⟨fun z => dslope τ a z ^ N * s (τ z),
    (hd.pow N).mul (AnalyticAt.fun_comp (by rwa [hτa]) hτ), ?_⟩
  have hlim : Tendsto τ (𝓝 a) (𝓝 a) := by
    have := hτ.continuousAt.tendsto
    rwa [hτa] at this
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hlim.eventually hr.eventually_analyticAt)]
    with z hz
  have h1 : HasDerivAt (E i)
      (∑ k ∈ Finset.range (N + 1), taylorCoeff a k (E i) * ((k : ℕ) * (τ z - a) ^ (k - 1) * 1) +
        (((N + 1 : ℕ) : ℂ) * (τ z - a) ^ N * 1 * r (τ z) +
          (τ z - a) ^ (N + 1) * deriv r (τ z))) (τ z) :=
    ((HasDerivAt.fun_sum fun k _ => (((hasDerivAt_id (τ z)).sub_const a).fun_pow k).const_mul
      (taylorCoeff a k (E i))).fun_add
      ((((hasDerivAt_id (τ z)).sub_const a).fun_pow (N + 1)).fun_mul
        hz.differentiableAt.hasDerivAt)).congr_of_eventuallyEq (Eventually.of_forall he)
  have e : τ z - a = (z - a) * dslope τ a z := by
    rw [← smul_eq_mul, sub_smul_dslope, hτa]
  rw [h1.deriv, Finset.sum_range_succ']
  simp only [Finset.sum_apply, Finset.prod_singleton, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hs]
  rw [show (z - a) ^ N * (dslope τ a z ^ N * (((N : ℂ) + 1) * r (τ z) +
      (τ z - a) * deriv r (τ z))) = (τ z - a) ^ N * (((N : ℂ) + 1) * r (τ z) +
      (τ z - a) * deriv r (τ z)) by rw [e, mul_pow]; ring]
  rw [Finset.sum_congr rfl fun k _ => mul_comm (taylorCoeff a (k + 1) (E i)) _]
  ring

/-- A monomial evaluated at test functions that depend on `z` has an expansion when their Taylor
coefficients have. -/
theorem hasExpansion_comp [Fintype ι'] [DecidableEq ι] {u : (ι' → ℂ → ℂ) → ℂ}
    (hu : u ∈ monomialSpan R Finset.univ) {T : ι' → ℂ → (ι → ℂ → ℂ) → ℂ → ℂ}
    {Js : ι' → Finset ι} (hd : Pairwise fun x y => Disjoint (Js x) (Js y))
    (hT : ∀ x, ∀ c ∈ R, ∀ k, HasExpansion R a (Js x) fun z E => taylorCoeff c k (T x z E)) :
    HasExpansion R a (Finset.univ.biUnion Js) fun z E => u fun x => T x z E := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨q, hq, rfl⟩ := hu
    exact HasExpansion.prod Finset.univ (fun x _ y _ hxy => hd hxy)
      fun x hx => hT x _ (hq x hx) _
  | zero => exact hasExpansion_zero
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact hu.const_mul c

end TopologicalRecursion
