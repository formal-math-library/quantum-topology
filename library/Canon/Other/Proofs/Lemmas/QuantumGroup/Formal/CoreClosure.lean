import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonElement
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData

/-!
# The closure of the core subalgebra in rank one

An element of `U_√ℏ` that is a finite combination of the dual family of the clasp element modulo
every power of the parameter is the sum of that family with some coefficients. In quantum `sl₂`
this holds of the inverse of the ribbon element, so the negative twist form is defined.

## Main results

* `Canon.FormalQuantumGroup.exists_claspExpansion`: expansions of elements of the closure.
* `Canon.FormalQuantumGroup.CoreClosure.inverse_expansion`: that of the inverse ribbon element.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- An element of the closure of the span of the dual family has an expansion in it. -/
theorem exists_claspExpansion (hs : IsStandardData D d w) {x : RootPower D.a d 1}
    (h : ∀ N : ℕ, ∃ y ∈ Submodule.span (PowerSeries k) (Set.range (claspDual D d w hs)),
      ∃ z, x - y = (X : PowerSeries k) ^ N • z) :
    ∃ e : PBWIndex w → PowerSeries k,
      HasAdicSum (X : PowerSeries k) (fun J ↦ e J • claspDual D d w hs J) x := by
  classical
  choose y hy z hz using h
  choose a ha using fun N ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (hy N)
  choose Φ hΦ using exists_claspCoordinate (h := hs) hs.isTopologicalBasis hs.isUnit_det
  set U : PBWIndex w → PowerSeries k :=
    fun J ↦ HAdic.squareParameter (k := k) (claspUnit D d w J) with hU0
  have hU : ∀ J, IsUnit (U J) := fun J ↦ isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (by
    rw [hU0, ← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_squareParameter]
    simpa using constantCoeff_claspUnit_ne_zero (D := D) (d := d) J))
  have hcoord : ∀ N J, Φ J x = a N J * (U J * X ^ J.degree) + X ^ N * Φ J (z N) := fun N J ↦ by
    conv_lhs => rw [← sub_add_cancel x (y N), hz N]
    rw [map_add, map_smul, smul_eq_mul, add_comm]
    congr 1
    rw [← ha N, Finsupp.sum, map_sum]
    simp only [map_smul, hΦ, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq']
    split_ifs with hJ
    · rfl
    · rw [Finsupp.notMem_support_iff.1 hJ, zero_mul]
  have hdiv : ∀ J, ∃ e, Φ J x = e * (U J * X ^ J.degree) := fun J ↦ by
    obtain ⟨u, hu⟩ := hU J
    refine ⟨a J.degree J + ↑u⁻¹ * Φ J (z J.degree), (hcoord J.degree J).trans ?_⟩
    rw [← hu, add_mul, mul_assoc (↑u⁻¹ : PowerSeries k), mul_left_comm (Φ J (z J.degree)),
      Units.inv_mul_cancel_left]
    ring
  choose e he using hdiv
  refine ⟨e, fun N ↦ ⟨(a N).support, fun s hsub ↦ ?_⟩⟩
  refine ⟨z N - ∑ J ∈ s, Φ J (z N) • rootLeg D.a d 0 (pbwMonomial D d w J.2.2 0 0 *
    fundamentalMonomial D d J.2.1 * pbwMonomial D d w 0 0 J.1), ?_⟩
  have key : ∀ J, e J • claspDual D d w hs J - a N J • claspDual D d w hs J =
      (X : PowerSeries k) ^ N • Φ J (z N) • rootLeg D.a d 0 (pbwMonomial D d w J.2.2 0 0 *
        fundamentalMonomial D d J.2.1 * pbwMonomial D d w 0 0 J.1) := fun J ↦ by
    rw [← sub_smul, claspDual, smul_smul, smul_smul]
    congr 1
    have := (he J).symm.trans (hcoord N J)
    linear_combination this
  rw [smul_sub, Finset.smul_sum, ← Finset.sum_congr rfl (fun J _ ↦ key J),
    Finset.sum_sub_distrib, ← hz N, ← ha N, Finsupp.sum,
    Finset.sum_subset hsub fun J _ hJ ↦ by rw [Finsupp.notMem_support_iff.1 hJ, zero_smul]]
  abel

namespace CoreClosure

/-- The Cartan matrix of `sl₂`. -/
abbrev A₁ : Fin 1 → Fin 1 → ℤ := (CartanDatum.typeA 1).a

/-- The scaling `1`. -/
abbrev d₁ : Fin 1 → ℚˣ := fun _ ↦ 1

/-- The product `√ℏ x` in `U_√ℏ(sl₂)`. -/
def scaled (x : FormalQuantumGroup A₁ d₁) : RootPower A₁ d₁ 1 :=
  (X : PowerSeries ℚ) • rootLeg A₁ d₁ 0 x

/-- The spanning monomials `(√ℏ F) ^ m (√ℏ H) ^ κ (√ℏ E) ^ n`. -/
def monomial (p : ℕ × ℕ × ℕ) : RootPower A₁ d₁ 1 :=
  scaled (F A₁ d₁ 0) ^ p.1 * scaled (H A₁ d₁ 0) ^ p.2.1 * scaled (E A₁ d₁ 0) ^ p.2.2

/-- The monomials modulo a power of the parameter. -/
def monomialSpan (N : ℕ) : Submodule (PowerSeries ℚ) (RootPower A₁ d₁ 1) :=
  Submodule.span (PowerSeries ℚ) (Set.range monomial) ⊔
    LinearMap.range (LinearMap.lsmul (PowerSeries ℚ) (RootPower A₁ d₁ 1) (X ^ N))

/-- The elements that preserve a submodule from the left. -/
def stabiliserOf (M : Submodule (PowerSeries ℚ) (RootPower A₁ d₁ 1)) :
    Subalgebra (PowerSeries ℚ) (RootPower A₁ d₁ 1) where
  carrier := {u | ∀ t ∈ M, u * t ∈ M}
  mul_mem' hu hv t ht := by rw [mul_assoc]; exact hu _ (hv _ ht)
  add_mem' hu hv t ht := by rw [add_mul]; exact Submodule.add_mem _ (hu _ ht) (hv _ ht)
  algebraMap_mem' r t ht := by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r ht

/-- The elements that preserve the span from the left. -/
abbrev stabiliser (N : ℕ) : Subalgebra (PowerSeries ℚ) (RootPower A₁ d₁ 1) :=
  stabiliserOf (monomialSpan N)

theorem monomial_mem (N : ℕ) (p : ℕ × ℕ × ℕ) : monomial p ∈ monomialSpan N :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨p, rfl⟩)

theorem X_pow_smul_mem (N : ℕ) (y : RootPower A₁ d₁ 1) :
    (X : PowerSeries ℚ) ^ N • y ∈ monomialSpan N :=
  Submodule.mem_sup_right ⟨y, rfl⟩

/-- Membership of the stabiliser is checked on the monomials. -/
theorem mem_stabiliser_iff {N : ℕ} {u : RootPower A₁ d₁ 1} :
    u ∈ stabiliser N ↔ ∀ p, u * monomial p ∈ monomialSpan N := by
  refine ⟨fun h p ↦ h _ (monomial_mem N p), fun h t ht ↦ ?_⟩
  obtain ⟨s, hs, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ht
  rw [mul_add, LinearMap.lsmul_apply, mul_smul_comm]
  refine Submodule.add_mem _ ?_ (X_pow_smul_mem N _)
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ ?_) (fun r _ _ hx ↦ ?_) hs
  · rintro _ ⟨p, rfl⟩
    exact h p
  · rw [mul_add]; exact Submodule.add_mem _ hx hy
  · rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- Multiples of the power of the parameter stabilise. -/
theorem X_pow_smul_mem_stabiliser (N : ℕ) (y : RootPower A₁ d₁ 1) :
    (X : PowerSeries ℚ) ^ N • y ∈ stabiliser N := fun t _ ↦ by
  rw [smul_mul_assoc]; exact X_pow_smul_mem N _

theorem scaled_mul_scaled (x y : FormalQuantumGroup A₁ d₁) :
    scaled x * scaled y = (X : PowerSeries ℚ) ^ 2 • rootLeg A₁ d₁ 0 (x * y) := by
  rw [scaled, scaled, smul_mul_smul_comm, ← map_mul, pow_two]

theorem scaled_pow (x : FormalQuantumGroup A₁ d₁) (m : ℕ) :
    scaled x ^ m = (X : PowerSeries ℚ) ^ m • rootLeg A₁ d₁ 0 (x ^ m) := by
  rw [scaled, smul_pow, map_pow]

section Of

variable {M : Submodule (PowerSeries ℚ) (RootPower A₁ d₁ 1)} (hm : ∀ p, monomial p ∈ M)
  (hM : ∀ u, (∀ p, u * monomial p ∈ M) → u ∈ stabiliserOf M)

include hm hM in
/-- `√ℏ F` preserves a submodule that contains the monomials and is tested on them. -/
theorem scaled_F_mem_of : scaled (F A₁ d₁ 0) ∈ stabiliserOf M :=
  hM _ fun p ↦ by
    convert hm (p.1 + 1, p.2.1, p.2.2) using 1
    simp [monomial, pow_succ', mul_assoc]

end Of

theorem scaled_F_mem (N : ℕ) : scaled (F A₁ d₁ 0) ∈ stabiliser N :=
  scaled_F_mem_of (monomial_mem N) fun _ ↦ mem_stabiliser_iff.2

/-- `H x = x (H + c)` after rescaling. -/
theorem scaled_H_mul (x : Free (Fin 1) ℚ) (c : ℚ)
    (h : Rel d₁ A₁ (C (freeH 0 * x - x * freeH 0 - c • x))) :
    scaled (H A₁ d₁ 0) * scaled (mk A₁ d₁ (C x)) =
      scaled (mk A₁ d₁ (C x)) * scaled (H A₁ d₁ 0) +
        (c • (X : PowerSeries ℚ)) • scaled (mk A₁ d₁ (C x)) := by
  have hm := mk_eq_mk_iff.2 (show C (freeH 0 * x - x * freeH 0 - c • x) - 0 ∈ _ by
    rw [sub_zero]; exact HAdic.subset_closedSpan _ h)
  simp only [map_sub, map_mul, map_zero, ← smul_constant, map_smul, sub_eq_iff_eq_add,
    zero_add] at hm
  rw [scaled_mul_scaled, scaled_mul_scaled, H, hm, map_add, smul_add, map_smul, scaled, smul_smul,
    smul_mul_assoc, smul_assoc, ← pow_two, smul_comm ((X : PowerSeries ℚ) ^ 2)]
  abel

/-- `√ℏ H` preserves a submodule that contains the monomials and is tested on them. -/
theorem scaled_H_mem_of {M : Submodule (PowerSeries ℚ) (RootPower A₁ d₁ 1)}
    (hm : ∀ p, monomial p ∈ M) (hM : ∀ u, (∀ p, u * monomial p ∈ M) → u ∈ stabiliserOf M) :
    scaled (H A₁ d₁ 0) ∈ stabiliserOf M := by
  refine hM _ fun ⟨m, κ, n⟩ ↦ ?_
  induction m with
  | zero =>
    convert hm (0, κ + 1, n) using 1
    simp [monomial, pow_succ', mul_assoc]
  | succ m ih =>
    have h0 : (A₁ 0 0 : ℚ) = 2 := by norm_num [A₁, CartanDatum.typeA, CartanMatrix.A]
    have h := scaled_H_mul (freeF 0) (-2) (by
      simpa [h0, sub_eq_add_neg] using Rel.H_F (d := d₁) (a := A₁) 0 0)
    rw [show monomial (m + 1, κ, n) = scaled (F A₁ d₁ 0) * monomial (m, κ, n) by
      simp [monomial, pow_succ', mul_assoc], ← mul_assoc, F, h, add_mul, mul_assoc, smul_mul_assoc]
    exact Submodule.add_mem _ (scaled_F_mem_of hm hM _ ih)
      (Submodule.smul_mem _ _ (scaled_F_mem_of hm hM _ (hm _)))

theorem scaled_H_mem (N : ℕ) : scaled (H A₁ d₁ 0) ∈ stabiliser N :=
  scaled_H_mem_of (monomial_mem N) fun _ ↦ mem_stabiliser_iff.2

/-- A series is the sum of its first terms up to a multiple of a power of the parameter. -/
theorem exists_sub_sum_eq {R : Type*} [Ring R] (u : PowerSeries R) (N : ℕ) :
    ∃ v, u - ∑ p ∈ Finset.range N, X ^ p * C (coeff p u) = X ^ N * v :=
  (X_pow_dvd_iff (φ := u - ∑ p ∈ Finset.range N, X ^ p * C (coeff p u))).2 fun m (hm : m < N) ↦ by
    simp [Finset.sum_ite_eq, hm]

/-- A series in `H` of degree at most `2 p + e` at `ℏ ^ p`, times `(√ℏ) ^ e`, is a series in
`√ℏ H`. -/
theorem cartan_mem {N e : ℕ} {u : PowerSeries (Free (Fin 1) ℚ)}
    (h : ∀ p, coeff p u ∈ Submodule.span ℚ {x | ∃ j ≤ 2 * p + e, freeH 0 ^ j = x}) :
    (X : PowerSeries ℚ) ^ e • rootLeg A₁ d₁ 0 (mk A₁ d₁ u) ∈ stabiliser N := by
  obtain ⟨v, hv⟩ := exists_sub_sum_eq u N
  rw [sub_eq_iff_eq_add] at hv
  rw [hv, map_add, map_add, smul_add, map_sum, map_sum, Finset.smul_sum, mk_X_pow_mul,
    rootLeg_smul, HAdic.squareParameter_X_pow, smul_smul, ← pow_add]
  refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun p _ ↦ ?_)
  · rw [show e + 2 * N = N + (e + N) by omega, pow_add, mul_smul]
    exact X_pow_smul_mem_stabiliser N _
  rw [mk_X_pow_mul, rootLeg_smul, HAdic.squareParameter_X_pow, smul_smul, ← pow_add]
  refine Submodule.span_induction (p := fun x _ ↦
    (X : PowerSeries ℚ) ^ (e + 2 * p) • rootLeg A₁ d₁ 0 (mk A₁ d₁ (C x)) ∈ stabiliser N) ?_
    (by simp) (fun _ _ _ _ hx hy ↦ ?_) (fun r _ _ hx ↦ ?_) (h p)
  · rintro _ ⟨j, hj, rfl⟩
    rw [show e + 2 * p = (e + 2 * p - j) + j by omega, pow_add, mul_smul, map_pow, map_pow,
      ← H, ← scaled_pow]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (scaled_H_mem N) j) _
  · rw [map_add, map_add, map_add, smul_add]; exact Subalgebra.add_mem _ hx hy
  · rw [← smul_constant, map_smul, map_smul, smul_comm]
    exact Subalgebra.smul_mem _ hx (algebraMap ℚ (PowerSeries ℚ) r) |> fun h ↦ by
      rwa [algebraMap_smul] at h

/-- The spans of the powers of `H` increase with the degree. -/
theorem mem_span_H_pow {a b : ℕ} (h : a ≤ b) {x : Free (Fin 1) ℚ}
    (hx : x ∈ Submodule.span ℚ {y | ∃ j ≤ a, freeH 0 ^ j = y}) :
    x ∈ Submodule.span ℚ {y | ∃ j ≤ b, freeH 0 ^ j = y} :=
  Submodule.span_mono (by rintro _ ⟨j, hj, rfl⟩; exact ⟨j, hj.trans h, rfl⟩) hx

/-- The exponentials of multiples of `H` stabilise. -/
theorem exp_mem (N : ℕ) {x : Free (Fin 1) ℚ} (e : ℕ) (he : e ≤ 2)
    (hx : ∀ p, x ^ p ∈ Submodule.span ℚ {y | ∃ j ≤ e * p, freeH 0 ^ j = y}) :
    rootLeg A₁ d₁ 0 (mk A₁ d₁ (expSeries (k := ℚ) x)) ∈ stabiliser N := by
  have := cartan_mem (N := N) (e := 0) (u := expSeries (k := ℚ) x) fun p ↦ by
    rw [expSeries, coeff_mk]
    exact Submodule.smul_mem _ _ (mem_span_H_pow (by nlinarith) (hx p))
  simpa using this

theorem smul_H_pow_mem (c : ℚ) (p : ℕ) :
    (c • freeH (0 : Fin 1) : Free (Fin 1) ℚ) ^ p ∈
      Submodule.span ℚ {y | ∃ j ≤ 1 * p, freeH 0 ^ j = y} := by
  rw [smul_pow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, by simp, rfl⟩)

/-- The quotient `(K - K⁻¹) / (q - q⁻¹)` has degree at most `p + 1` in `H` at `ℏ ^ p`. -/
theorem coeff_kRatio_mem (p : ℕ) :
    coeff p (kRatio (k := ℚ) d₁ 0 (freeH (0 : Fin 1))) ∈
      Submodule.span ℚ {y : Free (Fin 1) ℚ | ∃ j ≤ p + 1, freeH (k := ℚ) 0 ^ j = y} := by
  rw [kRatio, coeff_scalarSeries_mul]
  refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  simp only [divX, kSeries, expSeries, coeff_mk, map_sub, smul_neg]
  refine Submodule.sub_mem _ ?_ ?_ <;> refine Submodule.smul_mem _ _ ?_
  · exact mem_span_H_pow (by omega) (smul_H_pow_mem _ (q.2 + 1))
  · rw [← neg_smul]
    exact mem_span_H_pow (by omega) (smul_H_pow_mem _ (q.2 + 1))

/-- `√ℏ E` preserves a submodule that contains the monomials, is tested on them and is preserved
by `ℏ (K - K⁻¹) / (q - q⁻¹)`. -/
theorem scaled_E_mem_of {M : Submodule (PowerSeries ℚ) (RootPower A₁ d₁ 1)}
    (hm : ∀ p, monomial p ∈ M) (hM : ∀ u, (∀ p, u * monomial p ∈ M) → u ∈ stabiliserOf M)
    (hρ : (X : PowerSeries ℚ) ^ 2 • rootLeg A₁ d₁ 0 (mk A₁ d₁
      (kRatio (k := ℚ) d₁ 0 (freeH 0))) ∈ stabiliserOf M) :
    scaled (E A₁ d₁ 0) ∈ stabiliserOf M := by
  refine hM _ fun ⟨m, κ, n⟩ ↦ ?_
  induction m with
  | zero =>
    induction κ with
    | zero =>
      convert hm (0, 0, n + 1) using 1
      simp [monomial, pow_succ']
    | succ κ ih =>
      have h0 : (A₁ 0 0 : ℚ) = 2 := by norm_num [A₁, CartanDatum.typeA, CartanMatrix.A]
      have h := scaled_H_mul (freeE 0) 2 (by
        simpa [h0] using Rel.H_E (d := d₁) (a := A₁) 0 0)
      rw [eq_comm, ← eq_sub_iff_add_eq] at h
      rw [show monomial (0, κ + 1, n) = scaled (H A₁ d₁ 0) * monomial (0, κ, n) by
        simp [monomial, pow_succ', mul_assoc], ← mul_assoc, E, h, sub_mul, mul_assoc,
        smul_mul_assoc]
      exact Submodule.sub_mem _ (scaled_H_mem_of hm hM _ ih) (Submodule.smul_mem _ _ ih)
  | succ m ih =>
    have hk : mk A₁ d₁ (C (freeE 0 * freeF 0 - freeF 0 * freeE 0)) =
        mk A₁ d₁ (kRatio (k := ℚ) d₁ 0 (freeH 0)) :=
      mk_eq_mk_iff.2 (HAdic.subset_closedSpan _ (by
        simpa using Rel.E_F (d := d₁) (a := A₁) 0 0))
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, sub_eq_iff_eq_add] at hk
    rw [show monomial (m + 1, κ, n) = scaled (F A₁ d₁ 0) * monomial (m, κ, n) by
      simp [monomial, pow_succ', mul_assoc], ← mul_assoc, scaled_mul_scaled, E, F, hk, map_add,
      smul_add, ← scaled_mul_scaled, ← F, ← E, add_mul, mul_assoc]
    exact Submodule.add_mem _ (hρ _ (hm _)) (scaled_F_mem_of hm hM _ ih)

theorem scaled_E_mem (N : ℕ) : scaled (E A₁ d₁ 0) ∈ stabiliser N :=
  scaled_E_mem_of (monomial_mem N) (fun _ ↦ mem_stabiliser_iff.2)
    (cartan_mem fun p ↦ mem_span_H_pow (by omega) (coeff_kRatio_mem p))

/-- The stabiliser lies in the span. -/
theorem mem_monomialSpan {N : ℕ} {u : RootPower A₁ d₁ 1} (h : u ∈ stabiliser N) :
    u ∈ monomialSpan N := by
  simpa [monomial] using h _ (monomial_mem N (0, 0, 0))

/-- The root vectors of the one-letter word are the generators. -/
theorem pbw_eq (J : PBWIndex ([0] : List (Fin 1))) :
    pbwMonomial (CartanDatum.typeA 1) d₁ [0] J.1 0 0 =
        algebraMap (PowerSeries ℚ) _ (invFactorial d₁ 0 (J.1 0)) * F A₁ d₁ 0 ^ J.1 0 *
          mk A₁ d₁ (expSeries (k := ℚ) (((J.1 0 : ℚ) / 2) • freeH 0)) ∧
      pbwMonomial (CartanDatum.typeA 1) d₁ [0] 0 0 J.2.2 =
        algebraMap (PowerSeries ℚ) _ (invFactorial d₁ 0 (J.2.2 0)) * E A₁ d₁ 0 ^ J.2.2 0 := by
  constructor
  · simp [pbwMonomial, rootVectorF, braidWord, constSeries, cartanMonomial_zero, K,
      CartanDatum.wordRoot, invFactorial, qFactorial, half, F, div_eq_mul_inv]
  · simp [pbwMonomial, rootVectorE, braidWord, constSeries, cartanMonomial_zero, K_zero_eq_one,
      invFactorial, qFactorial, E]

/-- The ribbon element stabilises the span. -/
theorem ribbon_mem {r : RootPower A₁ d₁ 1}
    (hr : IsRibbonSum (CartanDatum.typeA 1) d₁ [0] r) (N : ℕ) : r ∈ stabiliser N := by
  obtain ⟨s, hs⟩ := hr.2 N
  obtain ⟨z, hz⟩ := hs s subset_rfl
  rw [sub_eq_iff_eq_add] at hz
  rw [hz]
  refine Subalgebra.add_mem _ (X_pow_smul_mem_stabiliser N z) (Subalgebra.sum_mem _ fun n _ ↦ ?_)
  rw [mul_smul]
  refine Subalgebra.smul_mem _ ?_ _
  have hc : ∀ y : PowerSeries ℚ,
      rootLeg A₁ d₁ 0 (algebraMap (PowerSeries ℚ) _ y) ∈ stabiliser N := fun y ↦ by
    rw [rootLeg_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  rw [(pbw_eq (n, 0, n)).1, (pbw_eq (n, 0, n)).2, ribbonCartan, K, map_mul, map_mul, map_mul,
    map_mul, map_mul, map_mul, two_mul, pow_add, show ∑ r, n r = n 0 by simp]
  have hc' := hc (invFactorial d₁ 0 (n 0))
  generalize rootLeg A₁ d₁ (0 : Fin 1) (algebraMap (PowerSeries ℚ) _ (invFactorial d₁ 0 (n 0))) = c
    at hc' ⊢
  simp only [map_pow]
  rw [show ∀ P Q R S T : RootPower A₁ d₁ 1,
      ((X : PowerSeries ℚ) ^ n 0 * X ^ n 0) • (c * P * Q * (R * S) * (c * T)) =
      c * ((X : PowerSeries ℚ) ^ n 0 • P) * Q * (R * S) * (c * ((X : PowerSeries ℚ) ^ n 0 • T))
    from fun P Q R S T ↦ by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]]
  rw [← smul_pow, ← smul_pow]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    hc' (Subalgebra.pow_mem _ (scaled_F_mem N) _)) (exp_mem N 1 one_le_two fun p ↦ ?_))
    (Subalgebra.mul_mem _ (exp_mem N 1 one_le_two fun p ↦ ?_) (exp_mem N 2 le_rfl fun p ↦ ?_)))
    (Subalgebra.mul_mem _ hc' (Subalgebra.pow_mem _ (scaled_E_mem N) _))
  · exact smul_H_pow_mem _ p
  · simpa [← neg_smul] using smul_H_pow_mem _ p
  · simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, smul_smul,
      Algebra.algebraMap_self, RingHom.id_apply, smul_pow, ← pow_two, ← pow_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2 * p, le_rfl, rfl⟩)

/-- An inverse of the ribbon element stabilises the span. -/
theorem inverse_mem {r x : RootPower A₁ d₁ 1}
    (hr : IsRibbonSum (CartanDatum.typeA 1) d₁ [0] r) (hx : x * r = 1) (N : ℕ) :
    x ∈ stabiliser N := by
  obtain ⟨y, hy⟩ := hr.exists_eq_one_add
  set t := 1 - r with ht
  have htN : t ^ N = (X : PowerSeries ℚ) ^ N • ((X : PowerSeries ℚ) ^ N • (-y) ^ N) := by
    rw [show t = (X : PowerSeries ℚ) ^ 2 • (-y) by rw [ht, hy, smul_neg]; abel, smul_pow, ← pow_mul,
      two_mul, pow_add, mul_smul]
  have hgeo : x = ∑ m ∈ Finset.range N, t ^ m + x * t ^ N := by
    have h := congrArg (x * ·) (mul_neg_geom_sum t N)
    simp only [show (1 : RootPower A₁ d₁ 1) - t = r by rw [ht]; abel, ← mul_assoc, hx, one_mul,
      mul_sub, mul_one] at h
    rw [h]; abel
  rw [hgeo, htN, mul_smul_comm]
  refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.pow_mem _ ?_ m)
    (X_pow_smul_mem_stabiliser N _)
  exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) (ribbon_mem hr N)

/-- The inverse quantum factorials have non-zero constant term. -/
theorem constantCoeff_invFactorial_ne_zero (j : ℕ) :
    constantCoeff (invFactorial d₁ (0 : Fin 1) j) ≠ 0 := by
  rw [invFactorial]
  have h0 : constantCoeff (qFactorial (q d₁ (0 : Fin 1)) j) ≠ 0 := by
    rw [map_qFactorial, show Units.map ((constantCoeff : PowerSeries ℚ →+* ℚ) : PowerSeries ℚ →* ℚ)
      (q d₁ (0 : Fin 1)) = 1 from Units.ext (constantCoeff_q_eq_one _), qFactorial_unit_one]
    exact_mod_cast j.factorial_ne_zero
  exact ((PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h0)).ringInverse.map
    constantCoeff).ne_zero

/-- Modulo every power of the parameter the monomials are combinations of the dual family. -/
theorem monomial_mem_span (N : ℕ) (p : ℕ × ℕ × ℕ) :
    monomial p ∈ Submodule.span (PowerSeries ℚ)
        (Set.range (claspDual (CartanDatum.typeA 1) d₁ [0] isStandardData_A1))
      ⊔ LinearMap.range (LinearMap.lsmul (PowerSeries ℚ) (RootPower A₁ d₁ 1) (X ^ N)) := by
  classical
  obtain ⟨m, κ, n⟩ := p
  set M := Submodule.span (PowerSeries ℚ)
        (Set.range (claspDual (CartanDatum.typeA 1) d₁ [0] isStandardData_A1))
    ⊔ LinearMap.range (LinearMap.lsmul (PowerSeries ℚ) (RootPower A₁ d₁ 1) (X ^ N)) with hM
  set K₁ := rootLeg A₁ d₁ (0 : Fin 1) (mk A₁ d₁ (expSeries (k := ℚ) (((m : ℚ) / 2) • freeH 0)))
  have hterm : ∀ l, scaled (F A₁ d₁ 0) ^ m * K₁ * scaled (H A₁ d₁ 0) ^ l *
      scaled (E A₁ d₁ 0) ^ n ∈ M := fun l ↦ by
    let J : PBWIndex ([0] : List (Fin 1)) := (fun _ ↦ n, fun _ ↦ l, fun _ ↦ m)
    have hfm : fundamentalMonomial (CartanDatum.typeA 1) d₁ J.2.1 =
        ((2 : ℚ) ^ l)⁻¹ • H A₁ d₁ 0 ^ l := by
      have hH : fundamentalH (CartanDatum.typeA 1) d₁ 0 = (2 : ℚ)⁻¹ • H A₁ d₁ 0 := by
        rw [fundamentalH, Fin.sum_univ_one]
        congr 1
        simp [gramMatrix, Matrix.inv_subsingleton, CartanDatum.typeA, CartanMatrix.A]
      simp [J, fundamentalMonomial, hH, smul_pow]
    have hdeg : J.degree = m + l + n := by simp [J, PBWIndex.degree]; omega
    set u := HAdic.squareParameter (k := ℚ) (claspUnit (CartanDatum.typeA 1) d₁ [0] J *
      invFactorial d₁ 0 m * invFactorial d₁ 0 n) * C ((2 : ℚ) ^ l)⁻¹ with hu
    have he : claspDual (CartanDatum.typeA 1) d₁ [0] isStandardData_A1 J = u •
        (scaled (F A₁ d₁ 0) ^ m * K₁ * scaled (H A₁ d₁ 0) ^ l * scaled (E A₁ d₁ 0) ^ n) := by
      have hC : ∀ c : ℚ, HAdic.squareParameter (k := ℚ) (C c) = C c :=
        (HAdic.squareParameter (k := ℚ) (A := ℚ)).commutes
      rw [claspDual, (pbw_eq (J.2.2, 0, J.1)).1, (pbw_eq (J.2.2, 0, J.1)).2, hfm, hdeg,
        ← algebraMap_smul (PowerSeries ℚ) ((2 : ℚ) ^ l)⁻¹]
      simp only [J, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, rootLeg_smul, map_mul,
        map_pow, scaled_pow, smul_smul, hu, K₁, mul_assoc]
      simp only [smul_eq_C_mul, map_mul, hC, pow_add]
      congr 1
      ring
    have hne : constantCoeff u ≠ 0 := by
      rw [hu, map_mul, ← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_squareParameter]
      simp [constantCoeff_claspUnit_ne_zero, constantCoeff_invFactorial_ne_zero]
    obtain ⟨v, hv⟩ := PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)
    have := Submodule.smul_mem M (↑v⁻¹ : PowerSeries ℚ)
      (Submodule.mem_sup_left (Submodule.subset_span ⟨J, rfl⟩) :
        claspDual _ d₁ [0] isStandardData_A1 J ∈ M)
    rwa [he, smul_smul, ← hv, Units.inv_mul, one_smul] at this
  set K₂ := rootLeg A₁ d₁ (0 : Fin 1) (mk A₁ d₁ (expSeries (k := ℚ) (-(((m : ℚ) / 2) • freeH 0))))
  have hK : K₁ * K₂ = 1 := by
    rw [← map_mul, ← map_mul, expSeries_mul_neg, map_one, map_one]
  have hpoly : ∃ P ∈ Submodule.span (PowerSeries ℚ) (Set.range fun l : ℕ ↦ scaled (H A₁ d₁ 0) ^ l),
      ∃ z, K₂ - P = (X : PowerSeries ℚ) ^ N • z := by
    set u := expSeries (k := ℚ) (-(((m : ℚ) / 2) • freeH (0 : Fin 1)) : Free (Fin 1) ℚ) with hu
    obtain ⟨v, hv⟩ := exists_sub_sum_eq u N
    refine ⟨rootLeg A₁ d₁ 0 (mk A₁ d₁ (∑ p ∈ Finset.range N, X ^ p * C (coeff p u))), ?_,
      (X : PowerSeries ℚ) ^ N • rootLeg A₁ d₁ 0 (mk A₁ d₁ v), ?_⟩
    · rw [map_sum, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [mk_X_pow_mul, rootLeg_smul, HAdic.squareParameter_X_pow, hu, expSeries, coeff_mk,
        ← neg_smul, smul_pow, smul_smul, ← smul_constant, map_smul, map_smul, map_pow, map_pow,
        map_pow, smul_comm, show 2 * p = p + p by omega, pow_add, ← H]
      refine Submodule.smul_of_tower_mem _ _ ?_
      rw [mul_smul, ← smul_pow, ← scaled]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    · rw [← map_sub, ← map_sub, hv, mk_X_pow_mul, rootLeg_smul, HAdic.squareParameter_X_pow,
        two_mul, pow_add, mul_smul]
  obtain ⟨P, hP, z, hz⟩ := hpoly
  have hsplit : monomial (m, κ, n) = scaled (F A₁ d₁ 0) ^ m * K₁ * P * scaled (H A₁ d₁ 0) ^ κ *
      scaled (E A₁ d₁ 0) ^ n + (X : PowerSeries ℚ) ^ N • (scaled (F A₁ d₁ 0) ^ m * K₁ * z *
      scaled (H A₁ d₁ 0) ^ κ * scaled (E A₁ d₁ 0) ^ n) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← hz, mul_sub, sub_mul, sub_mul,
      add_sub_cancel, mul_assoc (scaled (F A₁ d₁ 0) ^ m) K₁ K₂, hK, mul_one]
    rfl
  rw [hsplit]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right ⟨_, rfl⟩)
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ ?_) (fun r _ _ hx ↦ ?_) hP
  · rintro _ ⟨l, rfl⟩
    rw [mul_assoc (scaled (F A₁ d₁ 0) ^ m * K₁), ← pow_add]
    exact hterm _
  · simp only [mul_add, add_mul]; exact Submodule.add_mem _ hx hy
  · simp only [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The inverse of the ribbon element of quantum `sl₂` has an expansion in the dual family. -/
theorem inverse_expansion {r x : RootPower A₁ d₁ 1}
    (hr : IsRibbonSum (CartanDatum.typeA 1) d₁ [0] r) (hx : x * r = 1) :
    ∃ e : PBWIndex ([0] : List (Fin 1)) → PowerSeries ℚ, HasAdicSum (X : PowerSeries ℚ)
      (fun J ↦ e J • claspDual (CartanDatum.typeA 1) d₁ [0] isStandardData_A1 J) x := by
  refine exists_claspExpansion isStandardData_A1 fun N ↦ ?_
  have h := mem_monomialSpan (inverse_mem hr hx N)
  rw [monomialSpan] at h
  have h' : x ∈ Submodule.span (PowerSeries ℚ)
      (Set.range (claspDual (CartanDatum.typeA 1) d₁ [0] isStandardData_A1)) ⊔
      LinearMap.range (LinearMap.lsmul (PowerSeries ℚ) (RootPower A₁ d₁ 1) (X ^ N)) := by
    have hle : Submodule.span (PowerSeries ℚ) (Set.range monomial) ≤
        Submodule.span (PowerSeries ℚ)
        (Set.range (claspDual (CartanDatum.typeA 1) d₁ [0] isStandardData_A1)) ⊔
          LinearMap.range (LinearMap.lsmul (PowerSeries ℚ) (RootPower A₁ d₁ 1) (X ^ N)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact monomial_mem_span N p
    exact sup_le hle le_sup_right h
  obtain ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h'
  exact ⟨y, hy, z, by simp⟩

end CoreClosure

end Canon.FormalQuantumGroup

end
