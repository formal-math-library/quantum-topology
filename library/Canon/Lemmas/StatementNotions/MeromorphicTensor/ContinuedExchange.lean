/-
Continuation of exchange relations from formal series to meromorphic functions.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Exchange relations of a meromorphic function with polynomial coefficients

A meromorphic function `R` of operators with an expansion at `0` satisfies a relation
`R(ζ) A(ζ) = B(ζ) R(ζ)` with polynomials `A`, `B` off a discrete set when the expansion does so as
a formal series.  An exchange relation of the expansion with a sequence of operators gives such a
relation for each polynomial that makes the series of the exchange a polynomial.

## Main results

* `StatementNotions.MeromorphicTensor.mul_sum_C_mul_X_pow_eq`
* `StatementNotions.MeromorphicTensor.eventually_mul_sum_eq`
-/

noncomputable section

open Filter Topology Finset PowerSeries

namespace StatementNotions.MeromorphicTensor

section Formal

variable {A : Type*} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
/-- A polynomial is the series of its coefficients. -/
theorem sum_C_mul_X_pow_eq_mk {a : ℕ → A} {D : ℕ} (ha : ∀ n, D ≤ n → a n = 0) :
    ∑ k ∈ range D, C (a k) * (X : A⟦X⟧) ^ k = mk a := by
  ext n
  simp only [map_sum, coeff_C_mul_X_pow, coeff_mk]
  rw [sum_ite_eq]
  split_ifs with h
  exacts [rfl, (ha n (not_lt.1 fun h' => h (mem_range.2 h'))).symm]

/-- **The exchange relation of a series and a polynomial.** -/
theorem mul_sum_C_mul_X_pow_eq {r u φ : ℕ → A}
    (h : ∀ n t, r n * u t = ∑ y ∈ antidiagonal n, u (t + y.1) * φ y.1 * r y.2) {G : ℕ → ℂ} {D : ℕ}
    (hG : ∀ n, D ≤ n → G n = 0) (hN : ∀ n, D ≤ n → ∑ x ∈ antidiagonal n, G x.1 • φ x.2 = 0) :
    mk r * ∑ k ∈ range D, C (G k • u k) * X ^ k =
      (∑ k ∈ range D, C (u k * ∑ x ∈ antidiagonal k, G x.1 • φ x.2) * X ^ k) * mk r := by
  rw [sum_C_mul_X_pow_eq_mk fun n hn => by rw [hG n hn, zero_smul],
    sum_C_mul_X_pow_eq_mk fun n hn => by rw [hN n hn, mul_zero]]
  ext n
  simp only [coeff_mul, coeff_mk, mul_smul_comm, h, smul_sum, mul_sum, sum_mul, smul_mul_assoc,
    sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.2 + x.2.1, x.2.2), (x.1.2, x.2.1)⟩)
    (fun x => ⟨(x.2.2 + x.1.2, x.2.1), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    subst h2
    simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    subst h2
    simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp [mul_assoc]

end Formal

section Analytic

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The series is the expansion of the operators at `0`, coefficient by coefficient. -/
def IsExpansion (F : (Module.End ℂ M)⟦X⟧) (f : ℂ → Module.End ℂ M) : Prop :=
  ∀ (φ : Module.Dual ℂ M) (t : M), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
    HasSum (fun n => φ (coeff n F t) * ζ ^ n) (φ (f ζ t))

variable {F : (Module.End ℂ M)⟦X⟧} {f : ℂ → Module.End ℂ M}

/-- Constants on the right. -/
theorem IsExpansion.mul_C (h : IsExpansion F f) (a : Module.End ℂ M) :
    IsExpansion (F * C a) fun ζ => f ζ * a := fun φ t =>
  (h φ (a t)).mono fun ζ hζ => by simpa [coeff_mul_C] using hζ

/-- Constants on the left. -/
theorem IsExpansion.C_mul (h : IsExpansion F f) (a : Module.End ℂ M) :
    IsExpansion (C a * F) fun ζ => a * f ζ := fun φ t =>
  (h (φ ∘ₗ a) t).mono fun ζ hζ => by simpa [coeff_C_mul] using hζ

/-- Powers of the variable. -/
theorem IsExpansion.mul_X_pow (h : IsExpansion F f) (k : ℕ) :
    IsExpansion (F * X ^ k) fun ζ => ζ ^ k • f ζ := fun φ t =>
  (h φ t).mono fun ζ hζ => by
    rw [← hasSum_nat_add_iff' k, sum_eq_zero fun i hi => by
      rw [coeff_mul_X_pow', if_neg (not_le.2 (mem_range.1 hi)), LinearMap.zero_apply, map_zero,
        zero_mul], sub_zero]
    simp only [coeff_mul_X_pow, pow_add, LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact (hζ.mul_left (ζ ^ k)).congr_fun fun n => by ring

/-- Sums. -/
theorem IsExpansion.sum {ι : Type*} (s : Finset ι) {F : ι → (Module.End ℂ M)⟦X⟧}
    {f : ι → ℂ → Module.End ℂ M} (h : ∀ i ∈ s, IsExpansion (F i) (f i)) :
    IsExpansion (∑ i ∈ s, F i) fun ζ => ∑ i ∈ s, f i ζ := fun φ t =>
  (s.eventually_all.2 fun i hi => h i hi φ t).mono fun ζ hζ => by
    simpa [sum_mul] using hasSum_sum hζ

/-- A series has one sum near `0`. -/
theorem IsExpansion.eventually_eq {f' : ℂ → Module.End ℂ M} (h : IsExpansion F f)
    (h' : IsExpansion F f') (φ : Module.Dual ℂ M) (t : M) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), φ (f ζ t) = φ (f' ζ t) :=
  ((h φ t).and (h' φ t)).mono fun _ hζ => hζ.1.unique hζ.2

variable [FiniteDimensional ℂ M]

/-- **Polynomial exchange relations hold off a discrete set** when they hold for the expansion. -/
theorem eventually_mul_sum_eq (hF : IsExpansion F f)
    (hf : ∀ (φ : Module.Dual ℂ M) t, MeromorphicOn (fun ζ => φ (f ζ t)) Set.univ)
    {A B : ℕ → Module.End ℂ M} {D : ℕ} (h : F * ∑ k ∈ range D, C (A k) * X ^ k =
      (∑ k ∈ range D, C (B k) * X ^ k) * F) :
    ∀ᶠ ζ in codiscrete ℂ, ∑ k ∈ range D, ζ ^ k • (f ζ * A k) =
      ∑ k ∈ range D, ζ ^ k • (B k * f ζ) := by
  have h1 : IsExpansion (F * ∑ k ∈ range D, C (A k) * X ^ k) fun ζ =>
      ∑ k ∈ range D, ζ ^ k • (f ζ * A k) := by
    rw [mul_sum]
    exact IsExpansion.sum _ fun k _ => by
      rw [← mul_assoc]
      exact (hF.mul_C (A k)).mul_X_pow k
  have h2 : IsExpansion (F * ∑ k ∈ range D, C (A k) * X ^ k) fun ζ =>
      ∑ k ∈ range D, ζ ^ k • (B k * f ζ) := by
    rw [h, sum_mul]
    exact IsExpansion.sum _ fun k _ => by
      rw [mul_assoc, ← (commute_X_pow F k).eq, ← mul_assoc]
      exact (hF.C_mul (B k)).mul_X_pow k
  have hm : ∀ (E : ℕ → ℂ → Module.End ℂ M), (∀ k (φ : Module.Dual ℂ M) t,
      MeromorphicOn (fun ζ => φ (E k ζ t)) Set.univ) → ∀ (φ : Module.Dual ℂ M) t,
      MeromorphicOn (fun ζ => φ ((∑ k ∈ range D, ζ ^ k • E k ζ) t)) Set.univ :=
    fun E hE φ t x hx => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
      exact MeromorphicAt.fun_sum fun k _ =>
        ((MeromorphicAt.id x).fun_pow k).fun_mul (hE k φ t x hx)
  set b := Module.finBasis ℂ M
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    QuantumGroup.GTL.eventuallyEq_codiscrete_of_meromorphicOn
      (hm (fun k ζ => f ζ * A k) (fun k φ t => hf φ (A k t)) (b.coord i) (b j))
      (hm (fun k ζ => B k * f ζ) (fun k φ t => hf (φ ∘ₗ B k) t) (b.coord i) (b j))
      (h1.eventually_eq h2 (b.coord i) (b j))] with ζ hζ
  exact b.ext fun j => b.ext_elem fun i => hζ i j

omit [FiniteDimensional ℂ M] in
/-- The defect of the relation `f a = b f` for the sign `1`, of `a f = f b` for the sign `-1`. -/
def exchangeDefect (θ : ℤˣ) (f : Module.End ℂ M) :
    Module.End ℂ M × Module.End ℂ M →ₗ[ℂ] Module.End ℂ M :=
  if θ = 1 then LinearMap.mulLeft ℂ f ∘ₗ LinearMap.fst ℂ _ _ -
    LinearMap.mulRight ℂ f ∘ₗ LinearMap.snd ℂ _ _
  else LinearMap.mulLeft ℂ f ∘ₗ LinearMap.snd ℂ _ _ - LinearMap.mulRight ℂ f ∘ₗ LinearMap.fst ℂ _ _

omit [FiniteDimensional ℂ M] in
/-- The relation for the sign `1`. -/
theorem exchangeDefect_one_eq_zero_iff {f a b : Module.End ℂ M} :
    exchangeDefect 1 f (a, b) = 0 ↔ f * a = b * f := by
  rw [exchangeDefect, if_pos rfl]
  exact sub_eq_zero

omit [FiniteDimensional ℂ M] in
/-- The relation for the sign `-1`. -/
theorem exchangeDefect_neg_one_eq_zero_iff {f a b : Module.End ℂ M} :
    exchangeDefect (-1) f (a, b) = 0 ↔ f * b = a * f := by
  rw [exchangeDefect, if_neg (by decide)]
  exact sub_eq_zero

omit [FiniteDimensional ℂ M] in
/-- The relation is homogeneous. -/
theorem exchangeDefect_smul_eq_zero {θ : ℤˣ} {f a b : Module.End ℂ M}
    (h : exchangeDefect θ f (a, b) = 0) (z : ℂ) : exchangeDefect θ f (z • a, z • b) = 0 := by
  rw [← Prod.smul_mk, map_smul, h, smul_zero]

/-- **Polynomial exchange relations of a series or of its inverse** give those of the operators off
a discrete set. -/
theorem eventually_exchangeDefect_eq_zero {S : ℤˣ → (Module.End ℂ M)⟦X⟧}
    (hS : ∀ θ, S θ * S (-θ) = 1) (hf : IsExpansion (S 1) f)
    (hm : ∀ (φ : Module.Dual ℂ M) t, MeromorphicOn (fun ζ => φ (f ζ t)) Set.univ) {θ : ℤˣ}
    {A B : ℕ → Module.End ℂ M} {D : ℕ} (h : S θ * ∑ k ∈ range D, C (A k) * X ^ k =
      (∑ k ∈ range D, C (B k) * X ^ k) * S θ) :
    ∀ᶠ ζ in codiscrete ℂ, exchangeDefect θ (f ζ)
      (∑ k ∈ range D, ζ ^ k • A k, ∑ k ∈ range D, ζ ^ k • B k) = 0 := by
  rcases Int.units_eq_one_or θ with rfl | rfl
  · filter_upwards [eventually_mul_sum_eq hf hm h] with ζ hζ
    rw [exchangeDefect_one_eq_zero_iff, mul_sum, sum_mul]
    simpa only [mul_smul_comm, smul_mul_assoc] using hζ
  · have h' : S 1 * ∑ k ∈ range D, C (B k) * X ^ k = (∑ k ∈ range D, C (A k) * X ^ k) * S 1 := by
      have h1 := hS (-1)
      rw [neg_neg] at h1
      calc _ = S 1 * ((∑ k ∈ range D, C (B k) * X ^ k) * S (-1)) * S 1 := by
            rw [mul_assoc, mul_assoc _ (S (-1)), h1, mul_one]
        _ = _ := by rw [← h, ← mul_assoc, hS, one_mul]
    filter_upwards [eventually_mul_sum_eq hf hm h'] with ζ hζ
    rw [exchangeDefect_neg_one_eq_zero_iff, mul_sum, sum_mul]
    simpa only [mul_smul_comm, smul_mul_assoc] using hζ

end Analytic

/-- Linear conditions that depend on a parameter and hold for each member of a family in a
finite-dimensional space off a small set of parameters hold for all of them at once. -/
theorem eventually_forall_apply_eq_zero {ι E N α : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup N] [Module ℂ N] {𝓕 : Filter α} {w : ι → E}
    {L : α → E →ₗ[ℂ] N} (h : ∀ i, ∀ᶠ ζ in 𝓕, L ζ (w i) = 0) : ∀ᶠ ζ in 𝓕, ∀ i, L ζ (w i) = 0 := by
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) (Set.range w)).1
    (IsNoetherian.noetherian _)
  have h1 : ∀ᶠ ζ in 𝓕, ∀ y ∈ t, L ζ y = 0 := (t.eventually_all).2 fun y hy => by
    obtain ⟨i, rfl⟩ := ht hy
    exact h i
  filter_upwards [h1] with ζ hζ i
  have h2 : Submodule.span ℂ (t : Set E) ≤ LinearMap.ker (L ζ) := Submodule.span_le.2 hζ
  exact h2 (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)

end StatementNotions.MeromorphicTensor
